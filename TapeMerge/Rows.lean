module

public import TapeMerge.Main
public import TapeMerge.ElementaryCases

/-!
# Endpoint symbols and crossing replies
-/

public section
namespace TapeMerge

/-- **Lemma 5**. The caps include the small exceptions at the paired ends. -/
theorem endpointCaps : EndpointBounds :=
  endpointBounds unmarked Tables.smallFree Tables.elementOneGrid Tables.elementBothGrid

/-- **Lemma 6**. The cuts meet throughout the specified row. -/
theorem coveredRow (a b : EndSymbol) (m n i k j : ℕ)
    (hrow : i + k = m + 1) (hi : 2 ≤ i) (hk : 2 ≤ k)
    (hl : max (m + 2) (m + 1 + a.bit + b.bit) ≤ n)
    (hu : n ≤ min (a.P i + b.Q k) (min (a.Q i + b.P k) (a.Q i + b.Q k))) :
    (a.state b m n).answers i j :=
  rowCoverage endpointCaps (oneFour Tables.elementBothGrid) a b m n i k j hrow hi hk hl hu

end TapeMerge
