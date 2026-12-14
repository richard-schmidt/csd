import DDD.Examples.Exchange
import DDD.Examples.Problems

/-!
`csd-export`: writes the example workspace for the Julia side, and the context
map documents of `DDD.Examples.Problems.brokenMap` and `DDD.Examples.Exchange.map`
for the test of `csd-check`.

    lake env lean --run cli/CsdExport.lean [workspace] [broken-map] [example-map]

The default paths are `julia/data/workspace.json`, `cli/test/broken-map.json` and
`cli/test/example-map.json`.
-/

def main (args : List String) : IO UInt32 := do
  let workspace := args.headD "julia/data/workspace.json"
  let broken := (args.drop 1).headD "cli/test/broken-map.json"
  let exampleMap := (args.drop 2).headD "cli/test/example-map.json"
  IO.FS.writeFile workspace (DDD.Examples.Exchange.workspace.pretty ++ "\n")
  IO.println s!"csd-export: wrote {workspace}"
  IO.FS.writeFile broken (DDD.Examples.Problems.brokenMap.toJson.pretty ++ "\n")
  IO.println s!"csd-export: wrote {broken}"
  IO.FS.writeFile exampleMap (DDD.Examples.Exchange.map.toJson.pretty ++ "\n")
  IO.println s!"csd-export: wrote {exampleMap}"
  pure 0
