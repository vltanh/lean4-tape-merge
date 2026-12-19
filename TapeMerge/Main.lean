module

public import TapeMerge.Boundary
public import TapeMerge.LowCases
public import TapeMerge.Strategies
public import TapeMerge.Terminals
import Mathlib.Tactic.IntervalCases

/-!
# From the affine induction to the endpoint and savings theorems

The low-excess argument uses the shorter BB states of the induction. The
boundary grid covers the remaining initial lengths. At greater lengths the
fixed prefixes and the interior allocations cover every fresh comparison.
-/

public section

namespace TapeMerge
open Tables

theorem affine (f : Band) (h : Listed f) (m n : ℕ) (hf : f.fits m n) :
    (f.atSize m n).Holds := by
  refine bandInduction Listed ?_ allBase allSteps f h m n hf
  intro g hg x y hxy lo ih
  refine allLow g hg x y hxy lo lowBase ?_
  intro u v lt hu hv _ hw
  apply ih b66 Listed.k66 u v lt
  simp only [b66, Band.fits]
  omega

theorem unmarked : Large := by
  intro a b d ha hb hd m n hf
  apply affine _ _ m n hf
  interval_cases a <;> interval_cases b <;> interval_cases d
  · exact Listed.k0
  · exact Listed.k1
  · exact Listed.k2
  · exact Listed.k3
  · exact Listed.k4
  · exact Listed.k5
  · exact Listed.k6
  · exact Listed.k7
  · exact Listed.k8
  · exact Listed.k9
  · exact Listed.k10
  · exact Listed.k11
  · exact Listed.k12
  · exact Listed.k13
  · exact Listed.k14
  · exact Listed.k15
  · exact Listed.k58
  · exact Listed.k59
  · exact Listed.k60
  · exact Listed.k61
  · exact Listed.k62
  · exact Listed.k63
  · exact Listed.k64
  · exact Listed.k65
  · exact Listed.k66
  · exact Listed.k67
  · exact Listed.k68
  · exact Listed.k69
  · exact Listed.k70
  · exact Listed.k71
  · exact Listed.k72
  · exact Listed.k73

/-- The sufficient endpoint from the affine certificate, including the short lengths. -/
theorem endpoint (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) (h : n ≤ L19 m) :
    Optimum m n (m+n-1) :=
  endpoint19 unmarked smallFree m n hm hn h

/-- **Proposition 12** (`extra`). Natural subtraction takes the positive part
of the excess before rounding up. -/
theorem savings (m n : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) (hu : 36*n ≤ 77*m) :
    m+n-1-M m n ≤ (8*(19*n-(31*m+(if m < 16 then 5 else 11)))+346)/347 :=
  extra347 unmarked smallFree smallTail s108807 s124796 s123301 m n hm hn hu

end TapeMerge
