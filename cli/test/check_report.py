"""Checks the output of csd-check on the broken context map, the example map, the
map with policies over the whole map and the example certificate.

    python3 cli/test/check_report.py [csd-check]

The default executable is .lake/build/bin/csd-check. broken-map.json is
DDD.Examples.Problems.brokenMap, example-map.json is DDD.Examples.Exchange.map
with its notes (DDD.Examples.Exchange.exampleMap) and whole-map.json is
DDD.Examples.Shippers.map, all written by cli/CsdExport.lean; the expected
results below are those the #guard tests and
theorems of DDD/Examples/Problems.lean, DDD/Examples/Exchange.lean and
DDD/Examples/Shippers.lean state for them. The script exits with 0 when every
expectation holds and 1 otherwise.
"""

import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))

SCHEMA_KINDS = ["duplicateEntity", "duplicateGenerator", "referenceTarget", "referenceSource",
                "attributeSource", "equationNotParallel", "equationSource", "aggregateEntity",
                "aggregateOverlap", "missingOwner", "ownerCycle", "aggregateBoundary",
                "valueObjectFields", "valueObjectEntity", "keyEntity", "keyEmpty", "keyField",
                "subtypeEntity", "subtypeReference"]

EXPECTED_CONTEXTS = [("OrdersPL", False, ["eventName"]), ("Payments", False, ["aggregateBoundary"]),
                     ("Broken", False, SCHEMA_KINDS),
                     ("Untyped", False, ["undeclaredValueType", "nestedOptional"]),
                     ("Customers", True, []), ("Lines", True, []), ("Ping", True, []),
                     ("Pong", True, []), ("Prices", True, []), ("Sales", True, []),
                     ("SalesPL", True, []),
                     ("Billing", False, ["unreachedStage", "unreachedStage"])]
EXPECTED_VALUE_TYPES = (False, ["emptyEnumeration", "builtinTypeName"])
EXPECTED_ARROWS = [("billing", True, []), ("billingToShipping", False, ["equationImage"]),
                   ("streetToCity", False, ["keyNotKept"]), ("dangling", False, ["unknownSchema"]),
                   ("payers", False, ["kernelTranslation"]),
                   ("publishLines", False, ["publishedMember"]),
                   ("ping", False, ["asynchronousArrow"]), ("pong", True, []),
                   ("pricesRenamed", False, ["includeTranslation"]), ("salesPublish", True, []),
                   ("billingView", False, ["notFollowing", "policyFails"])]
# The claims about behaviour of the example map: the lifecycles of Orders and
# Payments, Payments following OrdersPL, the policies, and the asynchronous arrow.
EXPECTED_BEHAVIOUR = [
    ("Orders", "the lifecycle of Order in Orders reaches each of its stages"),
    ("Orders", "the policy settled of Order in Orders holds"),
    ("Payments", "the lifecycle of Invoice in Payments reaches each of its stages"),
    ("ordersPL_payments", "Payments follows OrdersPL on Order, asynchronously"),
    ("ordersPL_payments", "the policy invoiceReachable of ordersPL_payments on Order holds"),
    ("ordersPL_payments", "the policy invoiced of ordersPL_payments on Order holds"),
    ("ordersPL_payments", "the policy consistent of ordersPL_payments on Order holds"),
    ("ordersPL_payments", "the policy done of ordersPL_payments on Order holds"),
    ("ordersPL_payments", "the arrow ordersPL_payments, which glues asynchronously, goes out "
     "of a published language into a consumer")]
EXPECTED_MAP = (False, ["cycle", "routeEquation", "routeEquation"])
# The policies of OrdersPL over the whole map: three hold, one fails, with the
# state of the four lifecycles from which it fails.
WHOLE_OK = ["the policy notifiedPaid of Order in OrdersPL holds over the whole map",
            "the policy shippersAgree of Order in OrdersPL holds over the whole map",
            "the policy paidNotified of Order in OrdersPL holds over the whole map"]
WHOLE_FAILED = "the policy bothShipped of Order in OrdersPL holds over the whole map"
WHOLE_STATE = {"Orders": "paid", "Shipping": "shipped", "EagerShipping": "absent",
               "Notifications": "notified"}


def summary(entries):
    return [(e["name"], e["ok"], [p["kind"] for p in e["problems"]]) for e in entries]


def main(argv):
    exe = argv[1] if len(argv) > 1 else os.path.join(ROOT, ".lake/build/bin/csd-check")
    broken = os.path.join(HERE, "broken-map.json")
    certificate = os.path.join(ROOT, "julia/out/certificate.json")
    errors = []

    r = subprocess.run([exe, "--json", broken], capture_output=True, text=True)
    if r.returncode != 1:
        errors.append(f"broken map: exit code {r.returncode}, expected 1")
    report = json.loads(r.stdout)
    if report.get("kind") != "mapReport":
        errors.append(f"broken map: kind {report.get('kind')}, expected mapReport")
    if report.get("failed") != 15:
        errors.append(f"broken map: {report.get('failed')} failed, expected 15")
    whole = report.get("map", {})
    if (whole.get("ok"), [p["kind"] for p in whole.get("problems", [])]) != EXPECTED_MAP:
        errors.append(f"broken map: map {whole}")
    types = report.get("valueTypes", {})
    if (types.get("ok"), [p["kind"] for p in types.get("problems", [])]) != EXPECTED_VALUE_TYPES:
        errors.append(f"broken map: value types {types}")
    if summary(report["contexts"]) != EXPECTED_CONTEXTS:
        errors.append(f"broken map: contexts {summary(report['contexts'])}")
    if summary(report["arrows"]) != EXPECTED_ARROWS:
        errors.append(f"broken map: arrows {summary(report['arrows'])}")
    for entry in ([dict(types, name="valueTypes"), dict(whole, name="map")] + report["contexts"]
                  + report["arrows"]):
        for p in entry["problems"]:
            if not p.get("message"):
                errors.append(f"broken map: a problem of {entry['name']} has no message")

    r = subprocess.run([exe, broken], capture_output=True, text=True)
    if r.returncode != 1 or "is declared more than once" not in r.stdout:
        errors.append(f"broken map, text output: exit code {r.returncode}, "
                      "or no problem message in the output")
    if "FAILED the map has no cycle" not in r.stdout:
        errors.append("broken map, text output: the cycle is not reported")
    if ("FAILED Billing follows SalesPL on Order, asynchronously" not in r.stdout
            or "Billing does not follow SalesPL on Order" not in r.stdout):
        errors.append("broken map, text output: the consumer that does not follow is not reported")

    example = os.path.join(HERE, "example-map.json")
    r = subprocess.run([exe, "--json", example], capture_output=True, text=True)
    report = json.loads(r.stdout)
    if r.returncode != 0 or report.get("failed") != 0:
        errors.append(f"example map: exit code {r.returncode}, {report.get('failed')} failed")
    behaviour = [(e["name"], b["claim"]) for e in report["contexts"] + report["arrows"]
                 for b in e.get("behaviour", []) if b["ok"]]
    if sorted(behaviour) != sorted(EXPECTED_BEHAVIOUR):
        errors.append(f"example map: behaviour {behaviour}")
    r = subprocess.run([exe, example], capture_output=True, text=True)
    for _, claim in EXPECTED_BEHAVIOUR:
        if "ok     " + claim not in r.stdout:
            errors.append(f"example map, text output: no line for {claim}")

    whole_map = os.path.join(HERE, "whole-map.json")
    r = subprocess.run([exe, "--json", whole_map], capture_output=True, text=True)
    report = json.loads(r.stdout)
    if r.returncode != 1 or report.get("failed") != 1:
        errors.append(f"whole map: exit code {r.returncode}, {report.get('failed')} failed, "
                      "expected 1")
    claims = [(e["name"], b["claim"], b["ok"]) for e in report["contexts"] + report["arrows"]
              for b in e.get("behaviour", [])]
    if [c for c in claims if not c[2]] != [("OrdersPL", WHOLE_FAILED, False)]:
        errors.append(f"whole map: failed claims {[c for c in claims if not c[2]]}")
    if not all(("OrdersPL", c, True) in claims for c in WHOLE_OK):
        errors.append("whole map: a policy over the whole map is not reported to hold")
    problems = [p for e in report["contexts"] if e["name"] == "OrdersPL" for p in e["problems"]]
    if ([(p["kind"], p.get("entity"), p.get("policy"), p.get("state")) for p in problems]
            != [("policyFails", "Order", "bothShipped", WHOLE_STATE)]):
        errors.append(f"whole map: problems of OrdersPL {problems}")
    r = subprocess.run([exe, whole_map], capture_output=True, text=True)
    if ("FAILED " + WHOLE_FAILED not in r.stdout
            or "Orders paid, Shipping shipped, EagerShipping absent, Notifications notified"
            not in r.stdout):
        errors.append("whole map, text output: the failing policy or its state is not reported")

    r = subprocess.run([exe, "--json", certificate], capture_output=True, text=True)
    report = json.loads(r.stdout)
    if r.returncode != 0 or report.get("failed") != 0:
        errors.append(f"certificate: exit code {r.returncode}, {report.get('failed')} failed")
    if not all(c["ok"] and c["problems"] == [] for c in report["claims"]):
        errors.append("certificate: a claim is not ok or has problems")

    for e in errors:
        print("FAILED " + e)
    print("check_report: " + ("all expectations hold" if not errors else f"{len(errors)} failed"))
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
