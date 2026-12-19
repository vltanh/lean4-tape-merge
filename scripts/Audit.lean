module

public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
import all TapeMerge
import all TapeMerge.Apply
import all TapeMerge.Band
import all TapeMerge.Basic
import all TapeMerge.Blocks
import all TapeMerge.Boundary
import all TapeMerge.BoundaryLeft
import all TapeMerge.Consequences
import all TapeMerge.Counting
import all TapeMerge.Defs
import all TapeMerge.Elementary
import all TapeMerge.ElementaryCases
import all TapeMerge.Endpoints
import all TapeMerge.Families
import all TapeMerge.Finite
import all TapeMerge.Grid
import all TapeMerge.Interior
import all TapeMerge.Low
import all TapeMerge.LowCases
import all TapeMerge.Main
import all TapeMerge.Nine
import all TapeMerge.Rate
import all TapeMerge.Replay
import all TapeMerge.Responses
import all TapeMerge.Rows
import all TapeMerge.Schedule
import all TapeMerge.Seven
import all TapeMerge.Short
import all TapeMerge.Span
import all TapeMerge.Split
import all TapeMerge.State
import all TapeMerge.Step
import all TapeMerge.Strategies
import all TapeMerge.Tables.Cases00
import all TapeMerge.Tables.Cases01
import all TapeMerge.Tables.Cases02
import all TapeMerge.Tables.Cases03
import all TapeMerge.Tables.Cases04
import all TapeMerge.Tables.Cases05
import all TapeMerge.Tables.Cases06
import all TapeMerge.Tables.Cases07
import all TapeMerge.Tables.Cases08
import all TapeMerge.Tables.Cases09
import all TapeMerge.Tables.Cases10
import all TapeMerge.Tables.Cases11
import all TapeMerge.Tables.Cases12
import all TapeMerge.Tables.Cases13
import all TapeMerge.Tables.Cases14
import all TapeMerge.Tables.Cases15
import all TapeMerge.Tables.Cases16
import all TapeMerge.Tables.Cases17
import all TapeMerge.Tables.Cases18
import all TapeMerge.Tables.Cases19
import all TapeMerge.Tables.Cases20
import all TapeMerge.Tables.Cases21
import all TapeMerge.Tables.Cases22
import all TapeMerge.Tables.Cases23
import all TapeMerge.Tables.Cases24
import all TapeMerge.Tables.Cases25
import all TapeMerge.Tables.Cases26
import all TapeMerge.Tables.Cases27
import all TapeMerge.Tables.Cases28
import all TapeMerge.Terminals
import all TapeMerge.Threshold
import all TapeMerge.Words
import all Palomar.Solution

/-!
# Audit proof dependencies

Inspect the imported declarations of every project module, including private
lemmas and the proof terms generated from the finite deductions.
-/

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for m in env.header.moduleNames, data in env.header.moduleData do
    if m == `Palomar.Challenge then
      throwError "The proof depends on the challenge"
    if (`TapeMerge).isPrefixOf m || m == `Palomar.Solution then
      for name in data.constNames do
        let axs ← liftCoreM <| collectAxioms name
        if axs.any (!allowed.contains ·) then
          throwError m!"Unexpected axioms for {name} in {m}: {axs}"
        if m == `Palomar.Solution && (`TapeMerge.Palomar).isPrefixOf name then
          logInfo m!"{name} uses {axs}"

/-- Correspondence between the manuscript labels and the formal results.
The section label for Appendix C refers to its integer endpoint. -/
private meta def results : Array (String × Name) := #[
  ("result", ``TapeMerge.Palomar.affine),
  ("result", ``TapeMerge.Palomar.affine_large),
  ("threshold", ``TapeMerge.Palomar.golden),
  ("main", ``TapeMerge.Palomar.elementary),
  ("glue", ``TapeMerge.Score.split),
  ("bounds", ``TapeMerge.endpointCaps),
  ("row", ``TapeMerge.coveredRow),
  ("saving", ``TapeMerge.Palomar.elementary_savings),
  ("thm", ``TapeMerge.Palomar.crossing),
  ("thm", ``TapeMerge.Palomar.crossing_large),
  ("linear", ``TapeMerge.Palomar.linear_savings),
  ("limit", ``TapeMerge.Palomar.limit),
  ("limit", ``TapeMerge.Palomar.shape),
  ("span", ``TapeMerge.Palomar.rounding),
  ("assisted", ``TapeMerge.endpoint),
  ("extra", ``TapeMerge.savings)]

/-- Follow proof dependencies through local helpers up to the next mapped result. -/
private meta def citations (env : Environment) (localNames targets : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut stack := [root]
  let mut seen : NameSet := {}
  let mut found := #[]
  while true do
    let c :: rest := stack | break
    stack := rest
    if seen.contains c || !localNames.contains c then continue
    seen := seen.insert c
    if c != root && targets.contains c then
      found := found.push c
      continue
    let some info := env.find? c | continue
    let some value := info.value? (allowOpaque := true) | continue
    for n in value.getUsedConstants do
      if !seen.contains n then stack := n :: stack
  return found

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut localNames : NameSet := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`TapeMerge).isPrefixOf m || m == `Palomar.Solution then
      for n in data.constNames do localNames := localNames.insert n
  let targets : NameSet := results.foldl (fun acc r => acc.insert r.2) {}
  let mut rows := #[]
  for (label, n) in results do
    let refs := (citations env localNames targets n).map toString
    rows := rows.push s!"{label}\t{n}\t{label}\t{",".intercalate refs.toList}"
  IO.FS.writeFile ".lake/route_deps.tsv" ("\n".intercalate rows.toList ++ "\n")
