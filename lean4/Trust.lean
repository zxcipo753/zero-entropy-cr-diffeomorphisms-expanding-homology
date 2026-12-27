import Lean
import Shub
open Lean
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Shub).isPrefixOf mod do continue
    for info in data.constants do
      let name := info.name
      if info.isUnsafe then throwError "unsafe project declaration {name}"
      match info with
      | .axiomInfo _ => throwError "project axiom {name}"
      | .opaqueInfo _ => throwError "project opaque {name}"
      | _ => pure ()
      count := count + 1
  unless count > 0 do throwError "no project declarations"
  logInfo m!"project constants {count}, axioms 0, opaques 0, unsafe 0"
