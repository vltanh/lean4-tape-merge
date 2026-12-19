module

public import TapeMerge.Defs

/-!
# An upper bound for merging nine and fifteen keys

Smith and Lang, *Values of the merging function and algorithm design as a game*
(1994), §5.1, report a depth of 22. Each interval gives the possible numbers
of B keys below one A key. A comparison tightens a suffix of the lower bounds
or a prefix of the upper bounds. A subproblem can be translated or split into
consecutive blocks, allowing a decision tree to share subproofs.

The search in `scripts/nine.py` uses the sizes of the two sets of possible
outputs to choose queries. The proof checks both branches of every query.
-/

namespace TapeMerge.Nine

abbrev Box := List (ℕ × ℕ)

/-- The first row of the box is A at index a + 1. The column offset is b. -/
def Fits (n a b : ℕ) (s : Box) (w : Word) : Prop :=
  ∀ i, ∀ h : i < s.length, b + s[i].1 ≤ w (a + i + 1) ∧
    w (a + i + 1) ≤ b + s[i].2 ∧ b + s[i].2 ≤ n

def Agrees (a len : ℕ) (P : Word → Prop) : Prop :=
  ∀ u v, P u → P v → ∀ i, i < len → u (a + i + 1) = v (a + i + 1)

def Budget (m n k : ℕ) (P : Word → Prop) : Prop :=
  ∃ t, Solves m n P t ∧ ∀ w, P w → cost w t ≤ k

/-- Once the ranks in the box are known, a continuation can learn other ranks.
This permits consecutive subproblems to use additive budgets. -/
def Cert (s : Box) (k : ℕ) : Prop :=
  ∀ (m n a b t : ℕ) (P : Word → Prop), a + s.length ≤ m →
    (∀ w, P w → Valid m n w) → (∀ w, P w → Fits n a b s w) →
    (∀ Q : Word → Prop, (∀ w, Q w → P w) → Agrees a s.length Q → Budget m n t Q) →
    Budget m n (k + t) P

def shift (d : ℕ) (s : Box) : Box := s.map fun x => (d + x.1, d + x.2)

theorem move (d : ℕ) {s : Box} {k : ℕ} (hs : Cert s k) : Cert (shift d s) k := by
  intro m n a b t P ha hv hf next
  simp only [shift, List.length_map] at ha next
  apply hs m n a (b + d) t P ha hv _ next
  intro w hw i hi
  have h := hf w hw i (by simpa [shift] using hi)
  simpa only [shift, List.getElem_map, Nat.add_assoc] using h

theorem combine {s r : Box} {k l : ℕ} (hs : Cert s k) (hr : Cert r l) :
    Cert (s ++ r) (k + l) := by
  intro m n a b t P ha hv hf next
  rw [List.length_append] at ha next
  rw [Nat.add_assoc]
  apply hs m n a b (l + t) P (by omega) hv
  · intro w hw i hi
    have h := hf w hw i (by rw [List.length_append]; omega)
    simpa only [List.getElem_append_left hi] using h
  intro Q hQ eq
  apply hr m n (a + s.length) b t Q (by omega) (fun w hw => hv w (hQ w hw))
  · intro w hw i hi
    have h := hf w (hQ w hw) (s.length + i) (by rw [List.length_append]; omega)
    simpa only [List.getElem_append_right (Nat.le_add_right s.length i),
      Nat.add_sub_cancel_left, Nat.add_assoc] using h
  intro R hR eq'
  apply next R (fun w hw => hQ w (hR w hw))
  intro u v hu hv' i hi
  by_cases h : i < s.length
  · exact eq u v (hR u hu) (hR v hv') i h
  have e := eq' u v hu hv' (i - s.length) (by omega)
  rw [show a + s.length + (i - s.length) + 1 = a + i + 1 by omega] at e
  exact e

theorem point (m : ℕ) : Cert (List.replicate m (0, 0)) 0 := by
  intro m' n a b t P _ _ hf next
  rw [Nat.zero_add]
  apply next P (fun _ h => h)
  intro u v hu hv i hi
  have h := hf u hu i hi
  have h' := hf v hv i hi
  simp only [List.getElem_replicate, Nat.add_zero] at h h'
  omega

def yes (s : Box) (i j : ℕ) : Box :=
  s.mapIdx fun q x => (if i ≤ q then max x.1 (j + 1) else x.1, x.2)

def no (s : Box) (i j : ℕ) : Box :=
  s.mapIdx fun q x => (x.1, if q ≤ i then min x.2 j else x.2)

theorem ask (s : Box) (i j : ℕ) {k l : ℕ} (hy : Cert (yes s i j) k) (hn : Cert (no s i j) l)
    (hi : i < s.length := by decide) (hj : j < s[i].2 := by decide) :
    Cert s (max k l + 1) := by
  intro m n a b t P ha hv hf next
  by_cases hp : ∃ w, P w
  · have rb : b + j + 1 ≤ n := by
      obtain ⟨w, hw⟩ := hp
      have := (hf w hw i hi).2.2
      omega
    let Y := fun w => P w ∧ b + j + 1 ≤ w (a + i + 1)
    let N := fun w => P w ∧ w (a + i + 1) < b + j + 1
    have hY : Budget m n (k + t) Y := by
      apply hy m n a b t Y (by simpa [yes] using ha) (fun w hw => hv w hw.1)
      · intro w hw q hq
        simp only [yes, List.length_mapIdx] at hq
        obtain ⟨lo, up, bd⟩ := hf w hw.1 q hq
        simp only [yes, List.getElem_mapIdx]
        refine ⟨?_, up, bd⟩
        split
        · next h =>
          have := (hv w hw.1).2 (a + i + 1) (a + q + 1) (by omega) (by omega) (by omega)
          have := hw.2
          omega
        · exact lo
      · simp only [yes, List.length_mapIdx]
        exact fun Q h => next Q (fun w hw => (h w hw).1)
    have hN : Budget m n (l + t) N := by
      apply hn m n a b t N (by simpa [no] using ha) (fun w hw => hv w hw.1)
      · intro w hw q hq
        simp only [no, List.length_mapIdx] at hq
        obtain ⟨lo, up, bd⟩ := hf w hw.1 q hq
        simp only [no, List.getElem_mapIdx]
        refine ⟨lo, ?_⟩
        split
        · next h =>
          have := (hv w hw.1).2 (a + q + 1) (a + i + 1) (by omega) (by omega) (by omega)
          have := hw.2
          constructor <;> omega
        · exact ⟨up, bd⟩
      · simp only [no, List.length_mapIdx]
        exact fun Q h => next Q (fun w hw => (h w hw).1)
    obtain ⟨left, hleft, cleft⟩ := hY
    obtain ⟨right, hright, cright⟩ := hN
    refine ⟨.ask (a + i + 1) (b + j + 1) left right, ?_, ?_⟩
    · rw [Solves]
      exact ⟨by omega, by omega, by omega, rb, hleft, hright⟩
    · intro w hw
      rw [cost]
      split
      · next h => have := cleft w ⟨hw, h⟩; omega
      · next h => have := cright w ⟨hw, Nat.lt_of_not_ge h⟩; omega
  refine ⟨.leaf, ?_, fun w hw => (hp ⟨w, hw⟩).elim⟩
  rw [Solves]
  exact fun u _ hu => (hp ⟨u, hu⟩).elim

theorem solve {m n k : ℕ} (h : Cert (List.replicate m (0, n)) k) : CanMerge m n k := by
  change Budget m n k (Valid m n)
  rw [← Nat.add_zero k]
  apply h m n 0 0 0 (Valid m n) (by simp) (fun _ h => h)
  · intro w hw i hi
    simp only [List.length_replicate] at hi
    simp only [List.getElem_replicate, Nat.zero_add]
    exact ⟨Nat.zero_le _, hw.1 _ (by omega) (by omega), Nat.le_refl _⟩
  intro Q _ eq
  refine ⟨.leaf, ?_, fun _ _ => by simp [cost]⟩
  rw [Solves]
  intro u v hu hv i hi him
  have e := eq u v hu hv (i - 1) (by simp; omega)
  rw [show 0 + (i - 1) + 1 = i by omega] at e
  exact e

/- Decisions for the rank intervals. -/
private theorem node4 : Cert [(0,1)] 1 :=
  ask [(0,1)] 0 0 (move 1 (point 1)) (point 1)
private theorem node5 : Cert [(0,0), (0,1)] 1 :=
  combine (point 1) node4
private theorem node6 : Cert [(0,1), (0,1)] 2 :=
  ask [(0,1), (0,1)] 0 0 (move 1 (point 2)) node5
private theorem node8 : Cert [(0,1), (0,1), (1,1), (1,1), (1,1), (1,1)] 2 :=
  combine node6 (move 1 (point 4))
private theorem node9 : Cert [(0,1), (1,1), (1,1)] 1 :=
  combine node4 (move 1 (point 2))
private theorem node10 : Cert [(0,0), (0,0), (0,1)] 1 :=
  combine (point 1) node5
private theorem node11 : Cert [(0,1), (0,1), (0,1)] 2 :=
  ask [(0,1), (0,1), (0,1)] 1 0 node9 node10
private theorem node12 : Cert [(0,0), (0,1), (0,1), (0,1)] 2 :=
  combine (point 1) node11
private theorem node13 : Cert [(0,0), (0,0), (0,1), (0,1), (0,1)] 2 :=
  combine (point 1) node12
private theorem node14 : Cert [(0,0), (0,0), (0,0), (0,1), (0,1), (0,1)] 2 :=
  combine (point 1) node13
private theorem node15 : Cert [(0,1), (0,1), (0,1), (0,1), (0,1), (0,1)] 3 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,1), (0,1)] 2 0 node8 node14
private theorem node16 : Cert [(0,0), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)] 3 :=
  combine (point 1) node15
private theorem node17 : Cert [(0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)] 4 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)] 0 0 (move 1 (point 7)) node16
private theorem node18 : Cert [(0,0), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)] 4 :=
  combine (point 1) node17
private theorem node19 : Cert [(0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)] 5 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,1)] 0 0 (move 1 (point 8)) node18
private theorem node20 : Cert [(0,0), (1,2)] 1 :=
  combine (point 1) (move 1 node4)
private theorem node21 : Cert [(0,2), (1,2)] 3 :=
  ask [(0,2), (1,2)] 0 0 (move 1 node6) node20
private theorem node22 : Cert [(0,2), (1,2), (2,2)] 3 :=
  combine node21 (move 2 (point 1))
private theorem node23 : Cert [(0,2), (1,2), (2,2), (2,2)] 3 :=
  combine node22 (move 2 (point 1))
private theorem node24 : Cert [(0,2), (1,2), (2,2), (2,2), (2,2)] 3 :=
  combine node23 (move 2 (point 1))
private theorem node25 : Cert [(0,0), (0,1), (0,1)] 2 :=
  combine (point 1) node6
private theorem node26 : Cert [(0,0), (0,0), (0,1), (0,1)] 2 :=
  combine (point 1) node25
private theorem node27 : Cert [(0,1), (1,1), (1,1), (1,2), (1,2)] 3 :=
  combine node4 (move 1 node26)
private theorem node28 : Cert [(0,2), (1,2), (1,2), (1,2), (1,2)] 4 :=
  ask [(0,2), (1,2), (1,2), (1,2), (1,2)] 2 1 node24 node27
private theorem node29 : Cert [(0,2)] 2 :=
  ask [(0,2)] 0 0 (move 1 node4) (point 1)
private theorem node30 : Cert [(0,0), (0,2)] 2 :=
  combine (point 1) node29
private theorem node31 : Cert [(0,2), (0,2)] 3 :=
  ask [(0,2), (0,2)] 0 0 (move 1 node6) node30
private theorem node32 : Cert [(0,0), (0,2), (0,2)] 3 :=
  combine (point 1) node31
private theorem node33 : Cert [(0,2), (0,2), (0,2)] 4 :=
  ask [(0,2), (0,2), (0,2)] 0 0 (move 1 node11) node32
private theorem node34 : Cert [(0,0), (0,2), (0,2), (0,2)] 4 :=
  combine (point 1) node33
private theorem node35 : Cert [(0,0), (0,0), (0,2), (0,2), (0,2)] 4 :=
  combine (point 1) node34
private theorem node36 : Cert [(0,2), (0,2), (0,2), (0,2), (0,2)] 5 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,2)] 1 0 node28 node35
private theorem node37 : Cert [(0,0), (0,2), (0,2), (0,2), (0,2), (0,2)] 5 :=
  combine (point 1) node36
private theorem node38 : Cert [(0,2), (0,2), (0,2), (0,2), (0,2), (0,2)] 6 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,2), (0,2)] 0 0 (move 1 node15) node37
private theorem node39 : Cert [(0,0), (0,2), (0,2), (0,2), (0,2), (0,2), (0,2)] 6 :=
  combine (point 1) node38
private theorem node40 : Cert [(0,2), (0,2), (0,2), (0,2), (0,2), (0,2), (0,2)] 7 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,2), (0,2), (0,2)] 0 0 (move 1 node17) node39
private theorem node41 : Cert [(0,0), (0,2), (0,2), (0,2), (0,2), (0,2), (0,2), (0,2)] 7 :=
  combine (point 1) node40
private theorem node42 : Cert [(0,2), (0,2), (0,2), (0,2), (0,2), (0,2), (0,2), (0,2)] 8 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,2), (0,2), (0,2), (0,2)] 0 0 (move 1 node19) node41
private theorem node43 : Cert [(0,3)] 2 :=
  ask [(0,3)] 0 1 (move 2 node4) node4
private theorem node44 : Cert [(0,3), (3,3)] 2 :=
  combine node43 (move 3 (point 1))
private theorem node45 : Cert [(0,2), (2,2)] 2 :=
  combine node29 (move 2 (point 1))
private theorem node46 : Cert [(0,3), (2,3)] 3 :=
  ask [(0,3), (2,3)] 1 2 node44 node45
private theorem node47 : Cert [(0,3), (2,3), (3,3)] 3 :=
  combine node46 (move 3 (point 1))
private theorem node48 : Cert [(0,3), (2,3), (3,3), (3,3)] 3 :=
  combine node47 (move 3 (point 1))
private theorem node49 : Cert [(0,2), (2,2), (2,2)] 2 :=
  combine node45 (move 2 (point 1))
private theorem node50 : Cert [(0,2), (2,2), (2,2), (2,3)] 3 :=
  combine node49 (move 2 node4)
private theorem node51 : Cert [(0,3), (2,3), (2,3), (2,3)] 4 :=
  ask [(0,3), (2,3), (2,3), (2,3)] 2 2 node48 node50
private theorem node52 : Cert [(0,1), (1,1), (1,3), (1,3)] 4 :=
  combine node4 (move 1 node32)
private theorem node53 : Cert [(0,3), (1,3), (1,3), (1,3)] 5 :=
  ask [(0,3), (1,3), (1,3), (1,3)] 1 1 node51 node52
private theorem node54 : Cert [(0,3), (1,3), (1,3), (1,3), (3,3)] 5 :=
  combine node53 (move 3 (point 1))
private theorem node55 : Cert [(0,3), (1,3), (1,3), (1,3), (3,3), (3,3)] 5 :=
  combine node54 (move 3 (point 1))
private theorem node56 : Cert [(0,0), (0,0), (0,0), (0,1)] 1 :=
  combine (point 1) node10
private theorem node57 : Cert [(0,1), (0,1), (1,1), (1,1), (1,1), (1,2)] 3 :=
  combine node6 (move 1 node56)
private theorem node58 : Cert [(0,1), (1,1), (1,2)] 2 :=
  combine node4 (move 1 node5)
private theorem node59 : Cert [(0,0), (0,0), (0,2)] 2 :=
  combine (point 1) node30
private theorem node60 : Cert [(0,1), (0,1), (0,2)] 3 :=
  ask [(0,1), (0,1), (0,2)] 1 0 node58 node59
private theorem node61 : Cert [(0,0), (0,1), (0,1), (0,2)] 3 :=
  combine (point 1) node60
private theorem node62 : Cert [(0,0), (0,0), (0,1), (0,1), (0,2)] 3 :=
  combine (point 1) node61
private theorem node63 : Cert [(0,0), (0,0), (0,0), (0,1), (0,1), (0,2)] 3 :=
  combine (point 1) node62
private theorem node64 : Cert [(0,1), (0,1), (0,1), (0,1), (0,1), (0,2)] 4 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,1), (0,2)] 2 0 node57 node63
private theorem node65 : Cert [(0,1), (0,1), (1,1), (1,1), (1,2)] 3 :=
  combine node6 (move 1 node10)
private theorem node66 : Cert [(0,1), (0,2)] 3 :=
  ask [(0,1), (0,2)] 0 0 (move 1 node5) node30
private theorem node67 : Cert [(0,0), (0,1), (0,2)] 3 :=
  combine (point 1) node66
private theorem node68 : Cert [(0,0), (0,0), (0,1), (0,2)] 3 :=
  combine (point 1) node67
private theorem node69 : Cert [(0,0), (0,0), (0,0), (0,1), (0,2)] 3 :=
  combine (point 1) node68
private theorem node70 : Cert [(0,1), (0,1), (0,1), (0,1), (0,2)] 4 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,2)] 2 0 node65 node69
private theorem node71 : Cert [(0,0), (1,2), (1,2), (1,2), (1,2), (1,3)] 4 :=
  combine (point 1) (move 1 node70)
private theorem node72 : Cert [(0,2), (1,2), (1,2), (1,2), (1,2), (1,3)] 5 :=
  ask [(0,2), (1,2), (1,2), (1,2), (1,2), (1,3)] 0 0 (move 1 node64) node71
private theorem node73 : Cert [(0,3), (1,3), (1,3), (1,3), (1,3), (1,3)] 6 :=
  ask [(0,3), (1,3), (1,3), (1,3), (1,3), (1,3)] 4 2 node55 node72
private theorem node75 : Cert [(0,1), (1,1), (1,1), (1,1)] 1 :=
  combine node4 (move 1 (point 3))
private theorem node76 : Cert [(0,1), (0,1), (0,1), (0,1)] 3 :=
  ask [(0,1), (0,1), (0,1), (0,1)] 1 0 node75 node26
private theorem node77 : Cert [(0,2), (0,2), (0,2), (0,2)] 5 :=
  ask [(0,2), (0,2), (0,2), (0,2)] 0 0 (move 1 node76) node34
private theorem node78 : Cert [(0,0), (0,3)] 2 :=
  combine (point 1) node43
private theorem node79 : Cert [(0,3), (0,3)] 4 :=
  ask [(0,3), (0,3)] 0 0 (move 1 node31) node78
private theorem node80 : Cert [(0,0), (0,3), (0,3)] 4 :=
  combine (point 1) node79
private theorem node81 : Cert [(0,3), (0,3), (0,3)] 5 :=
  ask [(0,3), (0,3), (0,3)] 0 0 (move 1 node33) node80
private theorem node82 : Cert [(0,0), (0,3), (0,3), (0,3)] 5 :=
  combine (point 1) node81
private theorem node83 : Cert [(0,3), (0,3), (0,3), (0,3)] 6 :=
  ask [(0,3), (0,3), (0,3), (0,3)] 0 0 (move 1 node77) node82
private theorem node84 : Cert [(0,0), (0,3), (0,3), (0,3), (0,3)] 6 :=
  combine (point 1) node83
private theorem node85 : Cert [(0,0), (0,0), (0,3), (0,3), (0,3), (0,3)] 6 :=
  combine (point 1) node84
private theorem node86 : Cert [(0,3), (0,3), (0,3), (0,3), (0,3), (0,3)] 7 :=
  ask [(0,3), (0,3), (0,3), (0,3), (0,3), (0,3)] 1 0 node73 node85
private theorem node87 : Cert [(0,0), (0,3), (0,3), (0,3), (0,3), (0,3), (0,3)] 7 :=
  combine (point 1) node86
private theorem node88 : Cert [(0,3), (0,3), (0,3), (0,3), (0,3), (0,3), (0,3)] 8 :=
  ask [(0,3), (0,3), (0,3), (0,3), (0,3), (0,3), (0,3)] 0 0 (move 1 node40) node87
private theorem node89 : Cert [(0,0), (0,3), (0,3), (0,3), (0,3), (0,3), (0,3), (0,3)] 8 :=
  combine (point 1) node88
private theorem node90 : Cert [(0,3), (0,3), (0,3), (0,3), (0,3), (0,3), (0,3), (0,3)] 9 :=
  ask [(0,3), (0,3), (0,3), (0,3), (0,3), (0,3), (0,3), (0,3)] 0 0 (move 1 node42) node89
private theorem node91 : Cert [(0,3), (0,3), (0,3), (0,3), (0,3)] 7 :=
  ask [(0,3), (0,3), (0,3), (0,3), (0,3)] 0 0 (move 1 node36) node84
private theorem node92 : Cert [(0,0), (1,4), (1,4), (1,4)] 5 :=
  combine (point 1) (move 1 node81)
private theorem node93 : Cert [(0,4), (1,4), (1,4), (1,4)] 7 :=
  ask [(0,4), (1,4), (1,4), (1,4)] 0 0 (move 1 node83) node92
private theorem node94 : Cert [(0,0), (0,4), (1,4), (1,4), (1,4)] 7 :=
  combine (point 1) node93
private theorem node95 : Cert [(0,4), (0,4), (1,4), (1,4), (1,4)] 8 :=
  ask [(0,4), (0,4), (1,4), (1,4), (1,4)] 0 0 (move 1 node91) node94
private theorem node96 : Cert [(0,0), (0,4), (0,4), (1,4), (1,4), (1,4)] 8 :=
  combine (point 1) node95
private theorem node97 : Cert [(0,4), (0,4), (0,4), (1,4), (1,4), (1,4)] 9 :=
  ask [(0,4), (0,4), (0,4), (1,4), (1,4), (1,4)] 0 0 (move 1 node86) node96
private theorem node98 : Cert [(0,0), (0,4), (0,4), (0,4), (1,4), (1,4), (1,4)] 9 :=
  combine (point 1) node97
private theorem node99 : Cert [(0,4), (0,4), (0,4), (0,4), (1,4), (1,4), (1,4)] 10 :=
  ask [(0,4), (0,4), (0,4), (0,4), (1,4), (1,4), (1,4)] 0 0 (move 1 node88) node98
private theorem node100 : Cert [(0,0), (0,4), (0,4), (0,4), (0,4), (1,4), (1,4), (1,4)] 10 :=
  combine (point 1) node99
private theorem node101 : Cert [(0,4), (0,4), (0,4), (0,4), (0,4), (1,4), (1,4), (1,4)] 11 :=
  ask [(0,4), (0,4), (0,4), (0,4), (0,4), (1,4), (1,4), (1,4)] 0 0 (move 1 node90) node100
private theorem node102 : Cert [(0,1), (2,5), (2,5)] 5 :=
  combine node4 (move 2 node79)
private theorem node103 : Cert [(0,5), (2,5), (2,5)] 6 :=
  ask [(0,5), (2,5), (2,5)] 0 1 (move 2 node81) node102
private theorem node104 : Cert [(0,5), (2,5), (2,5), (5,5)] 6 :=
  combine node103 (move 5 (point 1))
private theorem node105 : Cert [(0,4)] 3 :=
  ask [(0,4)] 0 1 (move 2 node29) node4
private theorem node106 : Cert [(0,4), (4,4)] 3 :=
  combine node105 (move 4 (point 1))
private theorem node107 : Cert [(0,4), (3,4)] 4 :=
  ask [(0,4), (3,4)] 1 3 node106 node44
private theorem node108 : Cert [(0,4), (3,4), (4,4)] 4 :=
  combine node107 (move 4 (point 1))
private theorem node109 : Cert [(0,4), (3,4), (4,4), (4,4)] 4 :=
  combine node108 (move 4 (point 1))
private theorem node110 : Cert [(0,3), (3,3), (3,3)] 2 :=
  combine node44 (move 3 (point 1))
private theorem node111 : Cert [(0,3), (3,3), (3,3), (3,4)] 3 :=
  combine node110 (move 3 node4)
private theorem node112 : Cert [(0,4), (3,4), (3,4), (3,4)] 5 :=
  ask [(0,4), (3,4), (3,4), (3,4)] 2 3 node109 node111
private theorem node113 : Cert [(0,2), (2,2), (2,4), (2,4)] 5 :=
  combine node29 (move 2 node32)
private theorem node114 : Cert [(0,4), (2,4), (2,4), (2,4)] 6 :=
  ask [(0,4), (2,4), (2,4), (2,4)] 1 2 node112 node113
private theorem node115 : Cert [(0,5), (2,5), (2,5), (2,5)] 7 :=
  ask [(0,5), (2,5), (2,5), (2,5)] 3 4 node104 node114
private theorem node116 : Cert [(0,0), (0,5), (2,5), (2,5), (2,5)] 7 :=
  combine (point 1) node115
private theorem node117 : Cert [(0,5), (0,5), (2,5), (2,5), (2,5)] 9 :=
  ask [(0,5), (0,5), (2,5), (2,5), (2,5)] 0 0 (move 1 node95) node116
private theorem node118 : Cert [(0,0), (0,5), (0,5), (2,5), (2,5), (2,5)] 9 :=
  combine (point 1) node117
private theorem node119 : Cert [(0,5), (0,5), (0,5), (2,5), (2,5), (2,5)] 10 :=
  ask [(0,5), (0,5), (0,5), (2,5), (2,5), (2,5)] 0 0 (move 1 node97) node118
private theorem node120 : Cert [(0,0), (0,5), (0,5), (0,5), (2,5), (2,5), (2,5)] 10 :=
  combine (point 1) node119
private theorem node121 : Cert [(0,5), (0,5), (0,5), (0,5), (2,5), (2,5), (2,5)] 11 :=
  ask [(0,5), (0,5), (0,5), (0,5), (2,5), (2,5), (2,5)] 0 0 (move 1 node99) node120
private theorem node122 : Cert [(0,0), (0,5), (0,5), (0,5), (0,5), (2,5), (2,5), (2,5)] 11 :=
  combine (point 1) node121
private theorem node123 : Cert [(0,5), (0,5), (0,5), (0,5), (0,5), (2,5), (2,5), (2,5)] 12 :=
  ask [(0,5), (0,5), (0,5), (0,5), (0,5), (2,5), (2,5), (2,5)] 0 0 (move 1 node101) node122
private theorem node124 : Cert [(0,0), (1,3)] 2 :=
  combine (point 1) (move 1 node29)
private theorem node125 : Cert [(0,3), (1,3)] 4 :=
  ask [(0,3), (1,3)] 0 0 (move 1 node31) node124
private theorem node126 : Cert [(0,2), (4,6)] 4 :=
  combine node29 (move 4 node29)
private theorem node127 : Cert [(0,6), (4,6)] 5 :=
  ask [(0,6), (4,6)] 0 2 (move 3 node125) node126
private theorem node128 : Cert [(0,6), (4,6), (6,6)] 5 :=
  combine node127 (move 6 (point 1))
private theorem node129 : Cert [(0,2), (1,2), (1,2)] 3 :=
  ask [(0,2), (1,2), (1,2)] 1 1 node49 node58
private theorem node130 : Cert [(0,2), (4,5), (4,5)] 4 :=
  combine node29 (move 4 node6)
private theorem node131 : Cert [(0,5), (4,5), (4,5)] 5 :=
  ask [(0,5), (4,5), (4,5)] 0 2 (move 3 node129) node130
private theorem node132 : Cert [(0,6), (4,6), (4,6)] 6 :=
  ask [(0,6), (4,6), (4,6)] 2 5 node128 node131
private theorem node133 : Cert [(0,3), (0,3), (3,6)] 6 :=
  combine node79 (move 3 node43)
private theorem node134 : Cert [(0,6), (0,6), (3,6)] 7 :=
  ask [(0,6), (0,6), (3,6)] 1 3 node132 node133
private theorem node135 : Cert [(0,6), (0,6), (3,6), (6,6)] 7 :=
  combine node134 (move 6 (point 1))
private theorem node136 : Cert [(0,5)] 3 :=
  ask [(0,5)] 0 2 (move 3 node29) node29
private theorem node137 : Cert [(0,5), (5,5)] 3 :=
  combine node136 (move 5 (point 1))
private theorem node138 : Cert [(0,5), (4,5)] 4 :=
  ask [(0,5), (4,5)] 1 4 node137 node106
private theorem node139 : Cert [(0,5), (4,5), (5,5)] 4 :=
  combine node138 (move 5 (point 1))
private theorem node140 : Cert [(0,5), (4,5), (5,5), (5,5)] 4 :=
  combine node139 (move 5 (point 1))
private theorem node141 : Cert [(0,4), (4,4), (4,4)] 3 :=
  combine node106 (move 4 (point 1))
private theorem node142 : Cert [(0,4), (4,4), (4,4), (4,5)] 4 :=
  combine node141 (move 4 node4)
private theorem node143 : Cert [(0,5), (4,5), (4,5), (4,5)] 5 :=
  ask [(0,5), (4,5), (4,5), (4,5)] 2 4 node140 node142
private theorem node144 : Cert [(0,3), (3,3), (3,5), (3,5)] 5 :=
  combine node44 (move 3 node31)
private theorem node145 : Cert [(0,5), (3,5), (3,5), (3,5)] 6 :=
  ask [(0,5), (3,5), (3,5), (3,5)] 1 3 node143 node144
private theorem node146 : Cert [(0,2), (0,2), (3,5), (3,5)] 6 :=
  combine node31 (move 3 node31)
private theorem node147 : Cert [(0,5), (0,5), (3,5), (3,5)] 7 :=
  ask [(0,5), (0,5), (3,5), (3,5)] 1 2 node145 node146
private theorem node148 : Cert [(0,6), (0,6), (3,6), (3,6)] 8 :=
  ask [(0,6), (0,6), (3,6), (3,6)] 3 5 node135 node147
private theorem node149 : Cert [(0,6), (0,6), (3,6), (3,6), (6,6)] 8 :=
  combine node148 (move 6 (point 1))
private theorem node150 : Cert [(0,3), (0,3), (4,5)] 5 :=
  combine node79 (move 4 node4)
private theorem node151 : Cert [(0,5), (0,5), (4,5)] 6 :=
  ask [(0,5), (0,5), (4,5)] 1 3 node131 node150
private theorem node152 : Cert [(0,5), (0,5), (4,5), (5,5)] 6 :=
  combine node151 (move 5 (point 1))
private theorem node153 : Cert [(0,5), (0,5), (4,5), (5,5), (5,5)] 6 :=
  combine node152 (move 5 (point 1))
private theorem node154 : Cert [(0,0), (0,4)] 3 :=
  combine (point 1) node105
private theorem node155 : Cert [(0,4), (0,4)] 5 :=
  ask [(0,4), (0,4)] 0 0 (move 1 node79) node154
private theorem node156 : Cert [(0,4), (0,4), (4,4)] 5 :=
  combine node155 (move 4 (point 1))
private theorem node157 : Cert [(0,4), (0,4), (4,4), (4,4)] 5 :=
  combine node156 (move 4 (point 1))
private theorem node158 : Cert [(0,4), (0,4), (4,4), (4,4), (4,5)] 6 :=
  combine node157 (move 4 node4)
private theorem node159 : Cert [(0,5), (0,5), (4,5), (4,5), (4,5)] 7 :=
  ask [(0,5), (0,5), (4,5), (4,5), (4,5)] 3 4 node153 node158
private theorem node160 : Cert [(0,3), (0,3), (3,3), (3,5), (3,5)] 7 :=
  combine node79 (move 3 node32)
private theorem node161 : Cert [(0,5), (0,5), (3,5), (3,5), (3,5)] 8 :=
  ask [(0,5), (0,5), (3,5), (3,5), (3,5)] 2 3 node159 node160
private theorem node162 : Cert [(0,6), (0,6), (3,6), (3,6), (3,6)] 9 :=
  ask [(0,6), (0,6), (3,6), (3,6), (3,6)] 4 5 node149 node161
private theorem node163 : Cert [(0,0), (0,6), (0,6), (3,6), (3,6), (3,6)] 9 :=
  combine (point 1) node162
private theorem node164 : Cert [(0,6), (0,6), (0,6), (3,6), (3,6), (3,6)] 11 :=
  ask [(0,6), (0,6), (0,6), (3,6), (3,6), (3,6)] 0 0 (move 1 node119) node163
private theorem node165 : Cert [(0,0), (0,6), (0,6), (0,6), (3,6), (3,6), (3,6)] 11 :=
  combine (point 1) node164
private theorem node166 : Cert [(0,6), (0,6), (0,6), (0,6), (3,6), (3,6), (3,6)] 12 :=
  ask [(0,6), (0,6), (0,6), (0,6), (3,6), (3,6), (3,6)] 0 0 (move 1 node121) node165
private theorem node167 : Cert [(0,0), (0,6), (0,6), (0,6), (0,6), (3,6), (3,6), (3,6)] 12 :=
  combine (point 1) node166
private theorem node168 : Cert [(0,6), (0,6), (0,6), (0,6), (0,6), (3,6), (3,6), (3,6)] 13 :=
  ask [(0,6), (0,6), (0,6), (0,6), (0,6), (3,6), (3,6), (3,6)] 0 0 (move 1 node123) node167
private theorem node169 : Cert [(0,1), (2,4)] 3 :=
  combine node4 (move 2 node29)
private theorem node170 : Cert [(0,4), (2,4)] 4 :=
  ask [(0,4), (2,4)] 0 1 (move 2 node31) node169
private theorem node171 : Cert [(0,4), (2,4), (4,4)] 4 :=
  combine node170 (move 4 (point 1))
private theorem node172 : Cert [(0,2), (2,2), (2,3)] 3 :=
  combine node29 (move 2 node5)
private theorem node173 : Cert [(0,3), (2,3), (2,3)] 4 :=
  ask [(0,3), (2,3), (2,3)] 1 2 node110 node172
private theorem node174 : Cert [(0,4), (2,4), (2,4)] 5 :=
  ask [(0,4), (2,4), (2,4)] 2 3 node171 node173
private theorem node175 : Cert [(0,4), (2,4), (2,4), (4,4)] 5 :=
  combine node174 (move 4 (point 1))
private theorem node176 : Cert [(0,4), (2,4), (2,4), (4,4), (4,4)] 5 :=
  combine node175 (move 4 (point 1))
private theorem node177 : Cert [(0,3), (2,3), (3,3), (3,3), (3,4)] 4 :=
  combine node48 (move 3 node4)
private theorem node178 : Cert [(0,2), (2,2), (2,2), (2,3), (2,4)] 5 :=
  combine node49 (move 2 node66)
private theorem node179 : Cert [(0,3), (2,3), (2,3), (2,3), (2,4)] 6 :=
  ask [(0,3), (2,3), (2,3), (2,3), (2,4)] 2 2 node177 node178
private theorem node180 : Cert [(0,4), (2,4), (2,4), (2,4), (2,4)] 7 :=
  ask [(0,4), (2,4), (2,4), (2,4), (2,4)] 3 3 node176 node179
private theorem node181 : Cert [(0,2), (5,7), (5,7), (5,7), (5,7)] 7 :=
  combine node29 (move 5 node77)
private theorem node182 : Cert [(0,7), (5,7), (5,7), (5,7), (5,7)] 8 :=
  ask [(0,7), (5,7), (5,7), (5,7), (5,7)] 0 2 (move 3 node180) node181
private theorem node183 : Cert [(0,4), (4,4), (4,7), (4,7), (4,7)] 8 :=
  combine node106 (move 4 node81)
private theorem node184 : Cert [(0,7), (4,7), (4,7), (4,7), (4,7)] 9 :=
  ask [(0,7), (4,7), (4,7), (4,7), (4,7)] 1 4 node182 node183
private theorem node185 : Cert [(0,3), (0,3), (4,7), (4,7), (4,7)] 9 :=
  combine node79 (move 4 node81)
private theorem node186 : Cert [(0,7), (0,7), (4,7), (4,7), (4,7)] 10 :=
  ask [(0,7), (0,7), (4,7), (4,7), (4,7)] 1 3 node184 node185
private theorem node187 : Cert [(0,0), (0,7), (0,7), (4,7), (4,7), (4,7)] 10 :=
  combine (point 1) node186
private theorem node188 : Cert [(0,7), (0,7), (0,7), (4,7), (4,7), (4,7)] 12 :=
  ask [(0,7), (0,7), (0,7), (4,7), (4,7), (4,7)] 0 0 (move 1 node164) node187
private theorem node189 : Cert [(0,0), (0,7), (0,7), (0,7), (4,7), (4,7), (4,7)] 12 :=
  combine (point 1) node188
private theorem node190 : Cert [(0,7), (0,7), (0,7), (0,7), (4,7), (4,7), (4,7)] 13 :=
  ask [(0,7), (0,7), (0,7), (0,7), (4,7), (4,7), (4,7)] 0 0 (move 1 node166) node189
private theorem node191 : Cert [(0,0), (0,7), (0,7), (0,7), (0,7), (4,7), (4,7), (4,7)] 13 :=
  combine (point 1) node190
private theorem node192 : Cert [(0,7), (0,7), (0,7), (0,7), (0,7), (4,7), (4,7), (4,7)] 14 :=
  ask [(0,7), (0,7), (0,7), (0,7), (0,7), (4,7), (4,7), (4,7)] 0 0 (move 1 node168) node191
private theorem node193 : Cert [(0,1), (2,9), (2,9), (2,9), (2,9), (6,9), (6,9), (6,9)] 14 :=
  combine node4 (move 2 node190)
private theorem node194 : Cert [(0,9), (2,9), (2,9), (2,9), (2,9), (6,9), (6,9), (6,9)] 15 :=
  ask [(0,9), (2,9), (2,9), (2,9), (2,9), (6,9), (6,9), (6,9)] 0 1 (move 2 node192) node193
private theorem node195 : Cert [(0,3), (6,13), (6,13), (6,13), (6,13), (10,13), (10,13), (10,13)] 15 :=
  combine node43 (move 6 node190)
private theorem node196 : Cert [(0,13), (6,13), (6,13), (6,13), (6,13), (10,13), (10,13), (10,13)] 16 :=
  ask [(0,13), (6,13), (6,13), (6,13), (6,13), (10,13), (10,13), (10,13)] 0 3 (move 4 node194) node195
private theorem node197 : Cert [(0,1), (1,4)] 3 :=
  combine node4 (move 1 node43)
private theorem node198 : Cert [(0,4), (1,4)] 4 :=
  ask [(0,4), (1,4)] 0 1 (move 2 node31) node197
private theorem node199 : Cert [(0,0), (0,4), (1,4)] 4 :=
  combine (point 1) node198
private theorem node200 : Cert [(0,4), (0,4), (1,4)] 6 :=
  ask [(0,4), (0,4), (1,4)] 0 0 (move 1 node81) node199
private theorem node201 : Cert [(0,0), (0,4), (0,4), (1,4)] 6 :=
  combine (point 1) node200
private theorem node202 : Cert [(0,4), (0,4), (0,4), (1,4)] 7 :=
  ask [(0,4), (0,4), (0,4), (1,4)] 0 0 (move 1 node83) node201
private theorem node203 : Cert [(0,0), (1,5), (1,5), (2,5)] 6 :=
  combine (point 1) (move 1 node200)
private theorem node204 : Cert [(0,5), (1,5), (1,5), (2,5)] 8 :=
  ask [(0,5), (1,5), (1,5), (2,5)] 0 0 (move 1 node202) node203
private theorem node205 : Cert [(0,2), (4,8), (4,8), (5,8)] 8 :=
  combine node29 (move 4 node200)
private theorem node206 : Cert [(0,8), (4,8), (4,8), (5,8)] 9 :=
  ask [(0,8), (4,8), (4,8), (5,8)] 0 2 (move 3 node204) node205
private theorem node207 : Cert [(0,3), (0,3), (5,8), (5,8)] 8 :=
  combine node79 (move 5 node79)
private theorem node208 : Cert [(0,2), (0,3)] 4 :=
  ask [(0,2), (0,3)] 0 0 (move 1 node66) node78
private theorem node209 : Cert [(0,0), (0,2), (0,3)] 4 :=
  combine (point 1) node208
private theorem node210 : Cert [(0,2), (0,2), (0,3)] 5 :=
  ask [(0,2), (0,2), (0,3)] 0 0 (move 1 node60) node209
private theorem node211 : Cert [(0,0), (1,4)] 2 :=
  combine (point 1) (move 1 node43)
private theorem node212 : Cert [(0,3), (1,4)] 5 :=
  ask [(0,3), (1,4)] 0 0 (move 1 node208) node211
private theorem node213 : Cert [(0,0), (0,3), (1,4)] 5 :=
  combine (point 1) node212
private theorem node214 : Cert [(0,3), (0,3), (1,4)] 6 :=
  ask [(0,3), (0,3), (1,4)] 0 0 (move 1 node210) node213
private theorem node215 : Cert [(0,3), (0,3), (1,4), (5,8)] 8 :=
  combine node214 (move 5 node43)
private theorem node216 : Cert [(0,3), (0,3), (1,8), (5,8)] 9 :=
  ask [(0,3), (0,3), (1,8), (5,8)] 2 4 node207 node215
private theorem node217 : Cert [(0,8), (0,8), (1,8), (5,8)] 10 :=
  ask [(0,8), (0,8), (1,8), (5,8)] 1 3 node206 node216
private theorem node218 : Cert [(0,5), (5,5), (5,13), (5,13), (6,13), (10,13)] 13 :=
  combine node137 (move 5 node217)
private theorem node219 : Cert [(0,0), (0,6), (4,6)] 5 :=
  combine (point 1) node127
private theorem node220 : Cert [(0,3), (5,7)] 4 :=
  combine node43 (move 5 node29)
private theorem node221 : Cert [(0,7), (5,7)] 5 :=
  ask [(0,7), (5,7)] 0 3 (move 4 node125) node220
private theorem node222 : Cert [(0,0), (0,7), (5,7)] 5 :=
  combine (point 1) node221
private theorem node223 : Cert [(0,1), (0,7), (5,7)] 6 :=
  ask [(0,1), (0,7), (5,7)] 0 0 (move 1 node219) node222
private theorem node224 : Cert [(0,1), (0,7), (5,7), (7,7)] 6 :=
  combine node223 (move 7 (point 1))
private theorem node225 : Cert [(0,0), (0,5), (4,5), (4,5)] 5 :=
  combine (point 1) node131
private theorem node226 : Cert [(0,2), (5,6), (5,6)] 4 :=
  combine node29 (move 5 node6)
private theorem node227 : Cert [(0,6), (5,6), (5,6)] 5 :=
  ask [(0,6), (5,6), (5,6)] 0 2 (move 3 node173) node226
private theorem node228 : Cert [(0,0), (0,6), (5,6), (5,6)] 5 :=
  combine (point 1) node227
private theorem node229 : Cert [(0,1), (0,6), (5,6), (5,6)] 6 :=
  ask [(0,1), (0,6), (5,6), (5,6)] 0 0 (move 1 node225) node228
private theorem node230 : Cert [(0,1), (0,7), (5,7), (5,7)] 7 :=
  ask [(0,1), (0,7), (5,7), (5,7)] 3 6 node224 node229
private theorem node231 : Cert [(0,7), (0,7), (5,7), (5,7)] 8 :=
  ask [(0,7), (0,7), (5,7), (5,7)] 0 1 (move 2 node147) node230
private theorem node232 : Cert [(0,0), (0,4), (0,4)] 5 :=
  combine (point 1) node155
private theorem node233 : Cert [(0,4), (0,4), (0,4)] 6 :=
  ask [(0,4), (0,4), (0,4)] 0 0 (move 1 node81) node232
private theorem node234 : Cert [(0,4), (0,4), (0,4), (4,7)] 8 :=
  combine node233 (move 4 node43)
private theorem node235 : Cert [(0,7), (0,7), (0,7), (4,7)] 9 :=
  ask [(0,7), (0,7), (0,7), (4,7)] 2 4 node231 node234
private theorem node236 : Cert [(0,1), (3,9), (3,9), (6,9)] 8 :=
  combine node4 (move 3 node134)
private theorem node237 : Cert [(0,2), (4,7)] 4 :=
  combine node29 (move 4 node43)
private theorem node238 : Cert [(0,7), (4,7)] 5 :=
  ask [(0,7), (4,7)] 0 2 (move 3 node198) node237
private theorem node239 : Cert [(0,1), (0,2), (2,9), (6,9)] 8 :=
  combine node66 (move 2 node238)
private theorem node240 : Cert [(0,1), (0,9), (2,9), (6,9)] 9 :=
  ask [(0,1), (0,9), (2,9), (6,9)] 1 2 node236 node239
private theorem node241 : Cert [(0,9), (0,9), (2,9), (6,9)] 10 :=
  ask [(0,9), (0,9), (2,9), (6,9)] 0 1 (move 2 node235) node240
private theorem node242 : Cert [(0,4), (4,4), (4,13), (4,13), (6,13), (10,13)] 13 :=
  combine node106 (move 4 node241)
private theorem node243 : Cert [(0,5), (4,5), (4,13), (4,13), (6,13), (10,13)] 14 :=
  ask [(0,5), (4,5), (4,13), (4,13), (6,13), (10,13)] 1 4 node218 node242
private theorem node244 : Cert [(0,5), (4,5), (4,13), (4,13), (6,13), (10,13), (13,13)] 14 :=
  combine node243 (move 13 (point 1))
private theorem node245 : Cert [(0,5), (4,5), (7,12), (7,12), (11,12), (11,12), (11,12)] 11 :=
  combine node138 (move 7 node159)
private theorem node246 : Cert [(0,5), (5,5), (5,6)] 4 :=
  combine node137 (move 5 node4)
private theorem node247 : Cert [(0,4), (4,4), (4,6)] 5 :=
  combine node106 (move 4 node29)
private theorem node248 : Cert [(0,5), (4,5), (4,6)] 6 :=
  ask [(0,5), (4,5), (4,6)] 1 4 node246 node247
private theorem node249 : Cert [(0,5), (4,5), (4,6), (9,12), (11,12)] 9 :=
  combine node248 (move 9 node46)
private theorem node250 : Cert [(0,5), (4,5), (4,6), (7,8)] 7 :=
  combine node248 (move 7 node4)
private theorem node251 : Cert [(0,5), (4,5), (4,6), (6,6)] 6 :=
  combine node248 (move 6 (point 1))
private theorem node252 : Cert [(0,5), (4,5), (4,6), (4,6)] 7 :=
  ask [(0,5), (4,5), (4,6), (4,6)] 3 5 node251 node143
private theorem node253 : Cert [(0,5), (4,5), (4,6), (4,8)] 8 :=
  ask [(0,5), (4,5), (4,6), (4,8)] 3 6 node250 node252
private theorem node254 : Cert [(0,5), (4,5), (4,6), (4,8), (11,12)] 9 :=
  combine node253 (move 11 node4)
private theorem node255 : Cert [(0,5), (4,5), (4,6), (4,12), (11,12)] 10 :=
  ask [(0,5), (4,5), (4,6), (4,12), (11,12)] 3 8 node249 node254
private theorem node256 : Cert [(0,5), (4,5), (4,6), (4,12), (11,12), (12,12)] 10 :=
  combine node255 (move 12 (point 1))
private theorem node257 : Cert [(0,5), (4,5), (4,6), (4,12), (11,12), (12,12), (12,12)] 10 :=
  combine node256 (move 12 (point 1))
private theorem node258 : Cert [(0,0), (0,5)] 3 :=
  combine (point 1) node136
private theorem node259 : Cert [(0,6)] 3 :=
  ask [(0,6)] 0 2 (move 3 node43) node29
private theorem node260 : Cert [(0,0), (0,6)] 3 :=
  combine (point 1) node259
private theorem node261 : Cert [(0,1), (0,6)] 4 :=
  ask [(0,1), (0,6)] 0 0 (move 1 node258) node260
private theorem node262 : Cert [(0,0), (0,1), (0,6)] 4 :=
  combine (point 1) node261
private theorem node263 : Cert [(0,2), (2,2), (2,3), (2,8)] 6 :=
  combine node29 (move 2 node262)
private theorem node264 : Cert [(0,2), (0,7)] 5 :=
  ask [(0,2), (0,7)] 1 3 node237 node208
private theorem node265 : Cert [(0,0), (0,2), (0,7)] 5 :=
  combine (point 1) node264
private theorem node266 : Cert [(0,1), (1,1), (1,3), (1,8)] 6 :=
  combine node4 (move 1 node265)
private theorem node267 : Cert [(0,2), (1,2), (1,3), (1,8)] 7 :=
  ask [(0,2), (1,2), (1,3), (1,8)] 1 1 node263 node266
private theorem node268 : Cert [(0,1), (0,2), (5,7)] 5 :=
  combine node66 (move 5 node29)
private theorem node269 : Cert [(0,1), (0,2), (3,4)] 4 :=
  combine node66 (move 3 node4)
private theorem node270 : Cert [(0,1), (0,2), (0,2)] 4 :=
  ask [(0,1), (0,2), (0,2)] 0 0 (move 1 node25) node32
private theorem node271 : Cert [(0,1), (0,2), (0,4)] 5 :=
  ask [(0,1), (0,2), (0,4)] 2 2 node269 node270
private theorem node272 : Cert [(0,1), (0,2), (0,7)] 6 :=
  ask [(0,1), (0,2), (0,7)] 2 4 node268 node271
private theorem node273 : Cert [(0,2), (4,5), (4,6), (4,11)] 8 :=
  combine node29 (move 4 node272)
private theorem node274 : Cert [(0,5), (4,5), (4,6), (4,11)] 9 :=
  ask [(0,5), (4,5), (4,6), (4,11)] 0 2 (move 3 node267) node273
private theorem node275 : Cert [(0,5), (4,5), (4,6), (4,11), (11,11)] 9 :=
  combine node274 (move 11 (point 1))
private theorem node276 : Cert [(0,5), (4,5), (4,6), (4,11), (11,11), (11,11)] 9 :=
  combine node275 (move 11 (point 1))
private theorem node277 : Cert [(0,5), (4,5), (4,6), (4,11), (11,11), (11,11), (11,12)] 10 :=
  combine node276 (move 11 node4)
private theorem node278 : Cert [(0,5), (4,5), (4,6), (4,12), (11,12), (11,12), (11,12)] 11 :=
  ask [(0,5), (4,5), (4,6), (4,12), (11,12), (11,12), (11,12)] 5 11 node257 node277
private theorem node279 : Cert [(0,5), (4,5), (4,12), (4,12), (11,12), (11,12), (11,12)] 12 :=
  ask [(0,5), (4,5), (4,12), (4,12), (11,12), (11,12), (11,12)] 2 6 node245 node278
private theorem node280 : Cert [(0,5), (5,5), (5,10), (9,10)] 7 :=
  combine node137 (move 5 node138)
private theorem node281 : Cert [(0,6), (6,6)] 3 :=
  combine node259 (move 6 (point 1))
private theorem node282 : Cert [(0,6), (5,6)] 4 :=
  ask [(0,6), (5,6)] 1 5 node281 node137
private theorem node283 : Cert [(0,4), (4,4), (4,10), (9,10)] 7 :=
  combine node106 (move 4 node282)
private theorem node284 : Cert [(0,5), (4,5), (4,10), (9,10)] 8 :=
  ask [(0,5), (4,5), (4,10), (9,10)] 1 4 node280 node283
private theorem node285 : Cert [(0,5), (4,5), (6,8), (6,8)] 7 :=
  combine node138 (move 6 node31)
private theorem node286 : Cert [(0,5), (4,5), (4,5), (7,8)] 6 :=
  combine node131 (move 7 node4)
private theorem node287 : Cert [(0,5), (4,5), (4,5), (6,6)] 5 :=
  combine node131 (move 6 (point 1))
private theorem node288 : Cert [(0,5), (4,5), (4,5), (4,6)] 6 :=
  ask [(0,5), (4,5), (4,5), (4,6)] 3 5 node287 node143
private theorem node289 : Cert [(0,5), (4,5), (4,5), (4,8)] 7 :=
  ask [(0,5), (4,5), (4,5), (4,8)] 3 6 node286 node288
private theorem node290 : Cert [(0,5), (4,5), (4,8), (4,8)] 8 :=
  ask [(0,5), (4,5), (4,8), (4,8)] 2 5 node285 node289
private theorem node291 : Cert [(0,5), (4,5), (4,10), (4,10)] 9 :=
  ask [(0,5), (4,5), (4,10), (4,10)] 3 8 node284 node290
private theorem node292 : Cert [(0,5), (4,5), (4,10), (4,10), (10,10)] 9 :=
  combine node291 (move 10 (point 1))
private theorem node293 : Cert [(0,5), (4,5), (4,10), (4,10), (10,10), (10,12), (10,12)] 12 :=
  combine node292 (move 10 node31)
private theorem node294 : Cert [(0,5), (4,5), (4,12), (4,12), (10,12), (10,12), (10,12)] 13 :=
  ask [(0,5), (4,5), (4,12), (4,12), (10,12), (10,12), (10,12)] 4 10 node279 node293
private theorem node295 : Cert [(0,5), (4,5), (6,9), (6,9), (6,9)] 9 :=
  combine node138 (move 6 node81)
private theorem node296 : Cert [(0,0), (0,0), (0,4), (1,4)] 4 :=
  combine (point 1) node199
private theorem node297 : Cert [(0,1), (1,1), (1,1), (1,5), (2,5)] 5 :=
  combine node4 (move 1 node296)
private theorem node298 : Cert [(0,1), (2,5)] 3 :=
  combine node4 (move 2 node43)
private theorem node299 : Cert [(0,5), (2,5)] 5 :=
  ask [(0,5), (2,5)] 0 1 (move 2 node79) node298
private theorem node300 : Cert [(0,0), (0,5), (2,5)] 5 :=
  combine (point 1) node299
private theorem node301 : Cert [(0,1), (0,5), (2,5)] 6 :=
  ask [(0,1), (0,5), (2,5)] 0 0 (move 1 node199) node300
private theorem node302 : Cert [(0,0), (0,1), (0,5), (2,5)] 6 :=
  combine (point 1) node301
private theorem node303 : Cert [(0,0), (0,0), (0,1), (0,5), (2,5)] 6 :=
  combine (point 1) node302
private theorem node304 : Cert [(0,1), (0,1), (0,1), (0,5), (2,5)] 7 :=
  ask [(0,1), (0,1), (0,1), (0,5), (2,5)] 1 0 node297 node303
private theorem node305 : Cert [(0,1), (1,1), (1,5), (2,5)] 5 :=
  combine node4 (move 1 node199)
private theorem node306 : Cert [(0,0), (0,0), (0,5), (2,5)] 5 :=
  combine (point 1) node300
private theorem node307 : Cert [(0,1), (0,1), (0,5), (2,5)] 6 :=
  ask [(0,1), (0,1), (0,5), (2,5)] 1 0 node305 node306
private theorem node308 : Cert [(0,0), (1,2), (1,2), (1,6), (3,6)] 6 :=
  combine (point 1) (move 1 node307)
private theorem node309 : Cert [(0,2), (1,2), (1,2), (1,6), (3,6)] 8 :=
  ask [(0,2), (1,2), (1,2), (1,6), (3,6)] 0 0 (move 1 node304) node308
private theorem node310 : Cert [(0,2), (4,5), (4,5), (4,9), (6,9)] 8 :=
  combine node29 (move 4 node307)
private theorem node311 : Cert [(0,5), (4,5), (4,5), (4,9), (6,9)] 9 :=
  ask [(0,5), (4,5), (4,5), (4,9), (6,9)] 0 2 (move 3 node309) node310
private theorem node312 : Cert [(0,5), (4,5), (4,9), (4,9), (6,9)] 10 :=
  ask [(0,5), (4,5), (4,9), (4,9), (6,9)] 2 5 node295 node311
private theorem node313 : Cert [(0,5), (4,5), (4,9), (4,9), (6,9), (10,12), (10,12)] 13 :=
  combine node312 (move 10 node31)
private theorem node314 : Cert [(0,5), (4,5), (4,12), (4,12), (6,12), (10,12), (10,12)] 14 :=
  ask [(0,5), (4,5), (4,12), (4,12), (6,12), (10,12), (10,12)] 4 9 node294 node313
private theorem node315 : Cert [(0,5), (4,5), (4,13), (4,13), (6,13), (10,13), (10,13)] 15 :=
  ask [(0,5), (4,5), (4,13), (4,13), (6,13), (10,13), (10,13)] 6 12 node244 node314
private theorem node316 : Cert [(0,5), (4,5), (4,13), (4,13), (6,13), (10,13), (10,13), (13,13)] 15 :=
  combine node315 (move 13 (point 1))
private theorem node317 : Cert [(0,1), (3,4), (3,4)] 3 :=
  combine node4 (move 3 node6)
private theorem node318 : Cert [(0,4), (3,4), (3,4)] 4 :=
  ask [(0,4), (3,4), (3,4)] 0 1 (move 2 node129) node317
private theorem node319 : Cert [(0,4), (3,4), (3,4), (4,4)] 4 :=
  combine node318 (move 4 (point 1))
private theorem node320 : Cert [(0,4), (3,4), (3,4), (4,4), (4,4)] 4 :=
  combine node319 (move 4 (point 1))
private theorem node321 : Cert [(0,4), (3,4), (3,4), (4,4), (4,4), (4,4)] 4 :=
  combine node320 (move 4 (point 1))
private theorem node322 : Cert [(0,3), (3,3), (3,3), (3,3)] 2 :=
  combine node110 (move 3 (point 1))
private theorem node323 : Cert [(0,3), (3,3), (3,3), (3,3), (3,4), (3,4)] 4 :=
  combine node322 (move 3 node6)
private theorem node324 : Cert [(0,4), (3,4), (3,4), (3,4), (3,4), (3,4)] 5 :=
  ask [(0,4), (3,4), (3,4), (3,4), (3,4), (3,4)] 3 3 node321 node323
private theorem node325 : Cert [(0,2), (1,2), (3,4), (3,4), (3,4), (3,4)] 6 :=
  combine node21 (move 3 node76)
private theorem node326 : Cert [(0,4), (1,4), (3,4), (3,4), (3,4), (3,4)] 7 :=
  ask [(0,4), (1,4), (3,4), (3,4), (3,4), (3,4)] 1 2 node324 node325
private theorem node327 : Cert [(0,2), (1,2), (2,2), (2,4), (2,4), (2,4)] 7 :=
  combine node22 (move 2 node33)
private theorem node328 : Cert [(0,4), (1,4), (2,4), (2,4), (2,4), (2,4)] 8 :=
  ask [(0,4), (1,4), (2,4), (2,4), (2,4), (2,4)] 2 2 node326 node327
private theorem node329 : Cert [(0,0), (1,3), (1,3)] 3 :=
  combine (point 1) (move 1 node31)
private theorem node330 : Cert [(0,3), (1,3), (1,3)] 5 :=
  ask [(0,3), (1,3), (1,3)] 0 0 (move 1 node33) node329
private theorem node331 : Cert [(0,3), (1,3), (1,3), (3,3)] 5 :=
  combine node330 (move 3 (point 1))
private theorem node332 : Cert [(0,3), (1,3), (1,3), (3,3), (3,3)] 5 :=
  combine node331 (move 3 (point 1))
private theorem node333 : Cert [(0,2), (1,2), (2,2), (2,2), (2,3)] 4 :=
  combine node21 (move 2 node10)
private theorem node334 : Cert [(0,1), (1,1), (1,1), (1,2), (1,3)] 4 :=
  combine node4 (move 1 node68)
private theorem node335 : Cert [(0,2), (1,2), (1,2), (1,2), (1,3)] 5 :=
  ask [(0,2), (1,2), (1,2), (1,2), (1,3)] 2 1 node333 node334
private theorem node336 : Cert [(0,3), (1,3), (1,3), (1,3), (1,3)] 6 :=
  ask [(0,3), (1,3), (1,3), (1,3), (1,3)] 3 2 node332 node335
private theorem node337 : Cert [(0,2), (4,7), (5,7), (5,7), (5,7), (5,7)] 8 :=
  combine node29 (move 4 node336)
private theorem node338 : Cert [(0,7), (4,7), (5,7), (5,7), (5,7), (5,7)] 9 :=
  ask [(0,7), (4,7), (5,7), (5,7), (5,7), (5,7)] 0 2 (move 3 node328) node337
private theorem node339 : Cert [(0,5), (5,5), (5,12), (9,12), (10,12), (10,12), (10,12), (10,12)] 12 :=
  combine node137 (move 5 node338)
private theorem node340 : Cert [(0,3), (7,8), (7,8)] 4 :=
  combine node43 (move 7 node6)
private theorem node341 : Cert [(0,8), (7,8), (7,8)] 5 :=
  ask [(0,8), (7,8), (7,8)] 0 3 (move 4 node318) node340
private theorem node342 : Cert [(0,6), (5,6), (7,8)] 5 :=
  combine node282 (move 7 node4)
private theorem node343 : Cert [(0,8), (5,8), (7,8)] 6 :=
  ask [(0,8), (5,8), (7,8)] 1 6 node341 node342
private theorem node344 : Cert [(0,8), (5,8), (7,8), (8,8)] 6 :=
  combine node343 (move 8 (point 1))
private theorem node345 : Cert [(0,8), (5,8), (7,8), (8,8), (8,8)] 6 :=
  combine node344 (move 8 (point 1))
private theorem node346 : Cert [(0,8), (5,8), (7,8), (8,8), (8,8), (8,8)] 6 :=
  combine node345 (move 8 (point 1))
private theorem node347 : Cert [(0,7), (5,7), (7,7)] 5 :=
  combine node221 (move 7 (point 1))
private theorem node348 : Cert [(0,7), (5,7), (7,7), (7,7)] 5 :=
  combine node347 (move 7 (point 1))
private theorem node349 : Cert [(0,7), (5,7), (7,7), (7,7), (7,8), (7,8)] 7 :=
  combine node348 (move 7 node6)
private theorem node350 : Cert [(0,8), (5,8), (7,8), (7,8), (7,8), (7,8)] 8 :=
  ask [(0,8), (5,8), (7,8), (7,8), (7,8), (7,8)] 3 7 node346 node349
private theorem node351 : Cert [(0,6), (5,6), (6,6)] 4 :=
  combine node282 (move 6 (point 1))
private theorem node352 : Cert [(0,6), (5,6), (6,6), (6,8), (6,8), (6,8)] 8 :=
  combine node351 (move 6 node33)
private theorem node353 : Cert [(0,8), (5,8), (6,8), (6,8), (6,8), (6,8)] 9 :=
  ask [(0,8), (5,8), (6,8), (6,8), (6,8), (6,8)] 2 6 node350 node352
private theorem node354 : Cert [(0,4), (4,4), (4,12), (9,12), (10,12), (10,12), (10,12), (10,12)] 12 :=
  combine node106 (move 4 node353)
private theorem node355 : Cert [(0,5), (4,5), (4,12), (9,12), (10,12), (10,12), (10,12), (10,12)] 13 :=
  ask [(0,5), (4,5), (4,12), (9,12), (10,12), (10,12), (10,12), (10,12)] 1 4 node339 node354
private theorem node356 : Cert [(0,5), (4,5), (4,8), (4,8), (10,12), (10,12), (10,12), (10,12)] 13 :=
  combine node290 (move 10 node77)
private theorem node357 : Cert [(0,5), (4,5), (4,12), (4,12), (10,12), (10,12), (10,12), (10,12)] 14 :=
  ask [(0,5), (4,5), (4,12), (4,12), (10,12), (10,12), (10,12), (10,12)] 3 8 node355 node356
private theorem node358 : Cert [(0,5), (4,5), (4,9), (4,9), (6,9), (10,12), (10,12), (10,12)] 14 :=
  combine node312 (move 10 node33)
private theorem node359 : Cert [(0,5), (4,5), (4,12), (4,12), (6,12), (10,12), (10,12), (10,12)] 15 :=
  ask [(0,5), (4,5), (4,12), (4,12), (6,12), (10,12), (10,12), (10,12)] 4 9 node357 node358
private theorem node360 : Cert [(0,5), (4,5), (4,13), (4,13), (6,13), (10,13), (10,13), (10,13)] 16 :=
  ask [(0,5), (4,5), (4,13), (4,13), (6,13), (10,13), (10,13), (10,13)] 7 12 node316 node359
private theorem node361 : Cert [(0,13), (4,13), (4,13), (4,13), (6,13), (10,13), (10,13), (10,13)] 17 :=
  ask [(0,13), (4,13), (4,13), (4,13), (6,13), (10,13), (10,13), (10,13)] 1 5 node196 node360
private theorem node362 : Cert [(0,5), (0,5), (2,5)] 7 :=
  ask [(0,5), (0,5), (2,5)] 0 0 (move 1 node200) node300
private theorem node363 : Cert [(0,0), (0,5), (0,5), (2,5)] 7 :=
  combine (point 1) node362
private theorem node364 : Cert [(0,5), (0,5), (0,5), (2,5)] 8 :=
  ask [(0,5), (0,5), (0,5), (2,5)] 0 0 (move 1 node202) node363
private theorem node365 : Cert [(0,1), (1,7), (1,7), (4,7)] 8 :=
  combine node4 (move 1 node134)
private theorem node366 : Cert [(0,7), (1,7), (1,7), (4,7)] 9 :=
  ask [(0,7), (1,7), (1,7), (4,7)] 0 1 (move 2 node364) node365
private theorem node367 : Cert [(0,7), (1,7), (1,7), (4,7), (7,7)] 9 :=
  combine node366 (move 7 (point 1))
private theorem node368 : Cert [(0,3), (2,3), (3,3), (3,3), (3,3)] 3 :=
  combine node48 (move 3 (point 1))
private theorem node369 : Cert [(0,2), (2,2), (2,2), (2,3), (2,3)] 4 :=
  combine node49 (move 2 node6)
private theorem node370 : Cert [(0,3), (2,3), (2,3), (2,3), (2,3)] 5 :=
  ask [(0,3), (2,3), (2,3), (2,3), (2,3)] 2 2 node368 node369
private theorem node371 : Cert [(0,2), (5,6), (5,6), (5,6), (5,6)] 5 :=
  combine node29 (move 5 node76)
private theorem node372 : Cert [(0,6), (5,6), (5,6), (5,6), (5,6)] 6 :=
  ask [(0,6), (5,6), (5,6), (5,6), (5,6)] 0 2 (move 3 node370) node371
private theorem node373 : Cert [(0,4), (3,4), (5,6), (5,6), (5,6)] 6 :=
  combine node107 (move 5 node11)
private theorem node374 : Cert [(0,6), (3,6), (5,6), (5,6), (5,6)] 7 :=
  ask [(0,6), (3,6), (5,6), (5,6), (5,6)] 1 4 node372 node373
private theorem node375 : Cert [(0,4), (3,4), (3,4), (4,6), (4,6)] 7 :=
  combine node318 (move 4 node31)
private theorem node376 : Cert [(0,6), (3,6), (3,6), (4,6), (4,6)] 8 :=
  ask [(0,6), (3,6), (3,6), (4,6), (4,6)] 2 4 node374 node375
private theorem node377 : Cert [(0,2), (1,2), (4,6), (4,6)] 6 :=
  combine node21 (move 4 node31)
private theorem node378 : Cert [(0,1), (1,1), (1,3)] 3 :=
  combine node4 (move 1 node30)
private theorem node379 : Cert [(0,2), (1,2), (1,3)] 4 :=
  ask [(0,2), (1,2), (1,3)] 1 1 node172 node378
private theorem node380 : Cert [(0,2), (1,2), (1,3), (4,6)] 6 :=
  combine node379 (move 4 node29)
private theorem node381 : Cert [(0,2), (1,2), (1,6), (4,6)] 7 :=
  ask [(0,2), (1,2), (1,6), (4,6)] 2 3 node377 node380
private theorem node382 : Cert [(0,2), (1,2), (1,6), (4,6), (6,6)] 7 :=
  combine node381 (move 6 (point 1))
private theorem node383 : Cert [(0,2), (2,2), (2,5), (4,5), (4,5)] 6 :=
  combine node45 (move 2 node173)
private theorem node384 : Cert [(0,1), (1,1)] 1 :=
  combine node4 (move 1 (point 1))
private theorem node385 : Cert [(0,1), (1,1), (1,5), (4,5), (4,5)] 5 :=
  combine node384 (move 1 node318)
private theorem node386 : Cert [(0,2), (1,2), (1,5), (4,5), (4,5)] 7 :=
  ask [(0,2), (1,2), (1,5), (4,5), (4,5)] 1 1 node383 node385
private theorem node387 : Cert [(0,2), (1,2), (1,6), (4,6), (4,6)] 8 :=
  ask [(0,2), (1,2), (1,6), (4,6), (4,6)] 4 5 node382 node386
private theorem node388 : Cert [(0,6), (1,6), (1,6), (4,6), (4,6)] 9 :=
  ask [(0,6), (1,6), (1,6), (4,6), (4,6)] 1 2 node376 node387
private theorem node389 : Cert [(0,7), (1,7), (1,7), (4,7), (4,7)] 10 :=
  ask [(0,7), (1,7), (1,7), (4,7), (4,7)] 4 6 node367 node388
private theorem node390 : Cert [(0,7), (1,7), (1,7), (4,7), (4,7), (7,7)] 10 :=
  combine node389 (move 7 (point 1))
private theorem node391 : Cert [(0,6), (5,6), (6,6), (6,6)] 4 :=
  combine node351 (move 6 (point 1))
private theorem node392 : Cert [(0,5), (5,5), (5,5)] 3 :=
  combine node137 (move 5 (point 1))
private theorem node393 : Cert [(0,5), (5,5), (5,5), (5,6)] 4 :=
  combine node392 (move 5 node4)
private theorem node394 : Cert [(0,6), (5,6), (5,6), (5,6)] 5 :=
  ask [(0,6), (5,6), (5,6), (5,6)] 2 5 node391 node393
private theorem node395 : Cert [(0,4), (4,4), (4,6), (4,6)] 6 :=
  combine node106 (move 4 node31)
private theorem node396 : Cert [(0,6), (4,6), (4,6), (4,6)] 7 :=
  ask [(0,6), (4,6), (4,6), (4,6)] 1 4 node394 node395
private theorem node397 : Cert [(0,6), (4,6), (4,6), (4,6), (6,6)] 7 :=
  combine node396 (move 6 (point 1))
private theorem node398 : Cert [(0,6), (4,6), (4,6), (4,6), (6,6), (6,6)] 7 :=
  combine node397 (move 6 (point 1))
private theorem node399 : Cert [(0,5), (4,5), (5,5), (5,5), (5,5)] 4 :=
  combine node140 (move 5 (point 1))
private theorem node400 : Cert [(0,4), (4,4), (4,4), (4,5), (4,5)] 5 :=
  combine node141 (move 4 node6)
private theorem node401 : Cert [(0,5), (4,5), (4,5), (4,5), (4,5)] 6 :=
  ask [(0,5), (4,5), (4,5), (4,5), (4,5)] 2 4 node399 node400
private theorem node402 : Cert [(0,5), (4,5), (4,5), (4,5), (4,5), (6,6)] 6 :=
  combine node401 (move 6 (point 1))
private theorem node403 : Cert [(0,5), (4,5), (4,5), (5,5)] 5 :=
  combine node131 (move 5 (point 1))
private theorem node404 : Cert [(0,5), (4,5), (4,5), (5,5), (5,5)] 5 :=
  combine node403 (move 5 (point 1))
private theorem node405 : Cert [(0,5), (4,5), (4,5), (5,5), (5,5), (5,5)] 5 :=
  combine node404 (move 5 (point 1))
private theorem node406 : Cert [(0,4), (4,4), (4,4), (4,4)] 3 :=
  combine node141 (move 4 (point 1))
private theorem node407 : Cert [(0,4), (4,4), (4,4), (4,4), (4,5), (4,5)] 5 :=
  combine node406 (move 4 node6)
private theorem node408 : Cert [(0,5), (4,5), (4,5), (4,5), (4,5), (4,5)] 6 :=
  ask [(0,5), (4,5), (4,5), (4,5), (4,5), (4,5)] 3 4 node405 node407
private theorem node409 : Cert [(0,5), (4,5), (4,5), (4,5), (4,5), (4,6)] 7 :=
  ask [(0,5), (4,5), (4,5), (4,5), (4,5), (4,6)] 5 5 node402 node408
private theorem node410 : Cert [(0,6), (4,6), (4,6), (4,6), (4,6), (4,6)] 8 :=
  ask [(0,6), (4,6), (4,6), (4,6), (4,6), (4,6)] 4 5 node398 node409
private theorem node411 : Cert [(0,3), (3,3), (3,6), (4,6), (4,6), (4,6)] 7 :=
  combine node44 (move 3 node53)
private theorem node412 : Cert [(0,6), (3,6), (3,6), (4,6), (4,6), (4,6)] 9 :=
  ask [(0,6), (3,6), (3,6), (4,6), (4,6), (4,6)] 1 3 node410 node411
private theorem node413 : Cert [(0,1), (1,1), (1,1), (1,2)] 2 :=
  combine node4 (move 1 node10)
private theorem node414 : Cert [(0,2), (1,2), (1,2), (1,2)] 4 :=
  ask [(0,2), (1,2), (1,2), (1,2)] 2 1 node23 node413
private theorem node415 : Cert [(0,2), (1,2), (4,6), (5,6), (5,6), (5,6)] 7 :=
  combine node21 (move 4 node414)
private theorem node416 : Cert [(0,2), (1,2), (1,3), (5,6), (5,6), (5,6)] 6 :=
  combine node379 (move 5 node11)
private theorem node417 : Cert [(0,2), (1,2), (1,6), (5,6), (5,6), (5,6)] 8 :=
  ask [(0,2), (1,2), (1,6), (5,6), (5,6), (5,6)] 2 3 node415 node416
private theorem node418 : Cert [(0,2), (2,2), (2,4)] 4 :=
  combine node29 (move 2 node30)
private theorem node419 : Cert [(0,1), (1,1), (1,4)] 3 :=
  combine node4 (move 1 node78)
private theorem node420 : Cert [(0,2), (1,2), (1,4)] 5 :=
  ask [(0,2), (1,2), (1,4)] 1 1 node418 node419
private theorem node421 : Cert [(0,2), (1,2), (1,4), (4,4)] 5 :=
  combine node420 (move 4 (point 1))
private theorem node422 : Cert [(0,2), (1,2), (1,4), (4,4), (4,6), (4,6)] 8 :=
  combine node421 (move 4 node31)
private theorem node423 : Cert [(0,2), (1,2), (1,6), (4,6), (4,6), (4,6)] 9 :=
  ask [(0,2), (1,2), (1,6), (4,6), (4,6), (4,6)] 3 4 node417 node422
private theorem node424 : Cert [(0,6), (1,6), (1,6), (4,6), (4,6), (4,6)] 10 :=
  ask [(0,6), (1,6), (1,6), (4,6), (4,6), (4,6)] 1 2 node412 node423
private theorem node425 : Cert [(0,7), (1,7), (1,7), (4,7), (4,7), (4,7)] 11 :=
  ask [(0,7), (1,7), (1,7), (4,7), (4,7), (4,7)] 5 6 node390 node424
private theorem node426 : Cert [(0,3), (0,3), (6,13), (7,13), (7,13), (10,13), (10,13), (10,13)] 15 :=
  combine node79 (move 6 node425)
private theorem node427 : Cert [(0,3), (0,3), (0,5)] 6 :=
  ask [(0,3), (0,3), (0,5)] 2 3 node150 node81
private theorem node428 : Cert [(0,3), (0,3), (0,5), (7,13), (7,13), (10,13), (10,13), (10,13)] 15 :=
  combine node427 (move 7 node162)
private theorem node429 : Cert [(0,3), (0,3), (0,13), (7,13), (7,13), (10,13), (10,13), (10,13)] 16 :=
  ask [(0,3), (0,3), (0,13), (7,13), (7,13), (10,13), (10,13), (10,13)] 2 5 node426 node428
private theorem node430 : Cert [(0,2), (0,2), (2,2), (2,5)] 5 :=
  combine node31 (move 2 node78)
private theorem node431 : Cert [(0,0), (0,0), (0,4)] 3 :=
  combine (point 1) node154
private theorem node432 : Cert [(0,1), (1,1), (1,1), (1,5)] 4 :=
  combine node4 (move 1 node431)
private theorem node433 : Cert [(0,1), (0,5)] 4 :=
  ask [(0,1), (0,5)] 0 0 (move 1 node154) node258
private theorem node434 : Cert [(0,0), (0,1), (0,5)] 4 :=
  combine (point 1) node433
private theorem node435 : Cert [(0,0), (0,0), (0,1), (0,5)] 4 :=
  combine (point 1) node434
private theorem node436 : Cert [(0,1), (0,1), (0,1), (0,5)] 5 :=
  ask [(0,1), (0,1), (0,1), (0,5)] 1 0 node432 node435
private theorem node437 : Cert [(0,2), (0,2), (0,2), (0,5)] 6 :=
  ask [(0,2), (0,2), (0,2), (0,5)] 2 1 node430 node436
private theorem node438 : Cert [(0,2), (0,2), (0,5), (0,5)] 7 :=
  ask [(0,2), (0,2), (0,5), (0,5)] 2 2 node146 node437
private theorem node439 : Cert [(0,3), (3,6), (3,6)] 6 :=
  combine node43 (move 3 node79)
private theorem node440 : Cert [(0,1), (0,1), (3,5)] 4 :=
  combine node6 (move 3 node29)
private theorem node441 : Cert [(0,1), (0,1), (0,5)] 5 :=
  ask [(0,1), (0,1), (0,5)] 2 2 node440 node60
private theorem node442 : Cert [(0,2), (0,6)] 5 :=
  ask [(0,2), (0,6)] 1 3 node126 node208
private theorem node443 : Cert [(0,0), (0,2), (0,6)] 5 :=
  combine (point 1) node442
private theorem node444 : Cert [(0,2), (0,2), (0,6)] 6 :=
  ask [(0,2), (0,2), (0,6)] 0 0 (move 1 node441) node443
private theorem node445 : Cert [(0,3), (0,6), (0,6)] 7 :=
  ask [(0,3), (0,6), (0,6)] 1 2 node439 node444
private theorem node446 : Cert [(0,0), (0,3), (0,6), (0,6)] 7 :=
  combine (point 1) node445
private theorem node447 : Cert [(0,3), (0,3), (0,6), (0,6)] 8 :=
  ask [(0,3), (0,3), (0,6), (0,6)] 0 0 (move 1 node438) node446
private theorem node448 : Cert [(0,0), (1,4), (1,4)] 4 :=
  combine (point 1) (move 1 node79)
private theorem node449 : Cert [(0,4), (1,4), (1,4)] 6 :=
  ask [(0,4), (1,4), (1,4)] 0 0 (move 1 node81) node448
private theorem node450 : Cert [(0,2), (4,7), (4,7)] 6 :=
  combine node29 (move 4 node79)
private theorem node451 : Cert [(0,7), (4,7), (4,7)] 7 :=
  ask [(0,7), (4,7), (4,7)] 0 2 (move 3 node449) node450
private theorem node452 : Cert [(0,7), (4,7), (4,7), (7,7)] 7 :=
  combine node451 (move 7 (point 1))
private theorem node453 : Cert [(0,7), (4,7), (4,7), (4,7)] 8 :=
  ask [(0,7), (4,7), (4,7), (4,7)] 3 6 node452 node396
private theorem node454 : Cert [(0,3), (0,3), (0,6), (0,6), (6,13), (10,13), (10,13), (10,13)] 16 :=
  combine node447 (move 6 node453)
private theorem node455 : Cert [(0,3), (0,3), (0,13), (0,13), (6,13), (10,13), (10,13), (10,13)] 17 :=
  ask [(0,3), (0,3), (0,13), (0,13), (6,13), (10,13), (10,13), (10,13)] 3 6 node429 node454
private theorem node456 : Cert [(0,13), (0,13), (0,13), (0,13), (6,13), (10,13), (10,13), (10,13)] 18 :=
  ask [(0,13), (0,13), (0,13), (0,13), (6,13), (10,13), (10,13), (10,13)] 1 3 node361 node455
private theorem node457 : Cert [(0,0), (0,2), (1,2)] 3 :=
  combine (point 1) node21
private theorem node458 : Cert [(0,2), (0,2), (1,2)] 4 :=
  ask [(0,2), (0,2), (1,2)] 0 0 (move 1 node11) node457
private theorem node459 : Cert [(0,2), (0,2), (1,2), (2,2)] 4 :=
  combine node458 (move 2 (point 1))
private theorem node460 : Cert [(0,2), (0,2), (1,2), (2,2), (2,2)] 4 :=
  combine node459 (move 2 (point 1))
private theorem node461 : Cert [(0,2), (0,2), (1,2), (1,2), (1,2)] 5 :=
  ask [(0,2), (0,2), (1,2), (1,2), (1,2)] 3 1 node460 node65
private theorem node462 : Cert [(0,1), (2,4), (3,4), (3,4), (3,4)] 5 :=
  combine node4 (move 2 node414)
private theorem node463 : Cert [(0,4), (2,4), (3,4), (3,4), (3,4)] 6 :=
  ask [(0,4), (2,4), (3,4), (3,4), (3,4)] 0 1 (move 2 node461) node462
private theorem node464 : Cert [(0,2), (5,7), (6,7), (6,7), (6,7)] 6 :=
  combine node29 (move 5 node414)
private theorem node465 : Cert [(0,7), (5,7), (6,7), (6,7), (6,7)] 7 :=
  ask [(0,7), (5,7), (6,7), (6,7), (6,7)] 0 2 (move 3 node463) node464
private theorem node466 : Cert [(0,4), (0,4), (6,7), (6,7), (6,7)] 7 :=
  combine node155 (move 6 node11)
private theorem node467 : Cert [(0,7), (0,7), (6,7), (6,7), (6,7)] 8 :=
  ask [(0,7), (0,7), (6,7), (6,7), (6,7)] 1 4 node465 node466
private theorem node468 : Cert [(0,5), (0,5)] 5 :=
  ask [(0,5), (0,5)] 0 1 (move 2 node79) node433
private theorem node469 : Cert [(0,5), (0,5), (5,5)] 5 :=
  combine node468 (move 5 (point 1))
private theorem node470 : Cert [(0,5), (0,5), (5,5), (5,7), (5,7)] 8 :=
  combine node469 (move 5 node31)
private theorem node471 : Cert [(0,7), (0,7), (5,7), (5,7), (5,7)] 9 :=
  ask [(0,7), (0,7), (5,7), (5,7), (5,7)] 2 5 node467 node470
private theorem node472 : Cert [(0,4), (0,4), (0,4), (5,7), (5,7)] 9 :=
  combine node233 (move 5 node31)
private theorem node473 : Cert [(0,7), (0,7), (0,7), (5,7), (5,7)] 10 :=
  ask [(0,7), (0,7), (0,7), (5,7), (5,7)] 2 4 node471 node472
private theorem node474 : Cert [(0,3), (0,3), (4,6), (4,6)] 7 :=
  combine node79 (move 4 node31)
private theorem node475 : Cert [(0,6), (0,6), (4,6), (4,6)] 8 :=
  ask [(0,6), (0,6), (4,6), (4,6)] 1 3 node396 node474
private theorem node476 : Cert [(0,1), (3,9), (3,9), (7,9), (7,9)] 9 :=
  combine node4 (move 3 node475)
private theorem node477 : Cert [(0,1), (0,2), (5,9), (7,9), (7,9)] 8 :=
  combine node66 (move 5 node174)
private theorem node478 : Cert [(0,1), (0,2), (0,4), (7,9), (7,9)] 8 :=
  combine node271 (move 7 node31)
private theorem node479 : Cert [(0,1), (0,2), (0,9), (7,9), (7,9)] 9 :=
  ask [(0,1), (0,2), (0,9), (7,9), (7,9)] 2 4 node477 node478
private theorem node480 : Cert [(0,1), (0,9), (0,9), (7,9), (7,9)] 10 :=
  ask [(0,1), (0,9), (0,9), (7,9), (7,9)] 1 2 node476 node479
private theorem node481 : Cert [(0,9), (0,9), (0,9), (7,9), (7,9)] 11 :=
  ask [(0,9), (0,9), (0,9), (7,9), (7,9)] 0 1 (move 2 node473) node480
private theorem node482 : Cert [(0,0), (0,4), (0,4), (0,4)] 6 :=
  combine (point 1) node233
private theorem node483 : Cert [(0,4), (0,4), (0,4), (0,4)] 7 :=
  ask [(0,4), (0,4), (0,4), (0,4)] 0 0 (move 1 node83) node482
private theorem node484 : Cert [(0,0), (0,5), (0,5)] 5 :=
  combine (point 1) node468
private theorem node485 : Cert [(0,5), (0,5), (0,5)] 7 :=
  ask [(0,5), (0,5), (0,5)] 0 0 (move 1 node233) node484
private theorem node486 : Cert [(0,0), (0,5), (0,5), (0,5)] 7 :=
  combine (point 1) node485
private theorem node487 : Cert [(0,5), (0,5), (0,5), (0,5)] 8 :=
  ask [(0,5), (0,5), (0,5), (0,5)] 0 0 (move 1 node483) node486
private theorem node488 : Cert [(0,0), (0,5), (4,5)] 4 :=
  combine (point 1) node138
private theorem node489 : Cert [(0,0), (0,6), (5,6)] 4 :=
  combine (point 1) node282
private theorem node490 : Cert [(0,1), (0,6), (5,6)] 5 :=
  ask [(0,1), (0,6), (5,6)] 0 0 (move 1 node488) node489
private theorem node491 : Cert [(0,1), (2,4), (2,4)] 4 :=
  combine node4 (move 2 node31)
private theorem node492 : Cert [(0,1), (0,1), (3,4)] 3 :=
  combine node6 (move 3 node4)
private theorem node493 : Cert [(0,1), (0,1), (0,4)] 4 :=
  ask [(0,1), (0,1), (0,4)] 2 2 node492 node60
private theorem node494 : Cert [(0,1), (0,4), (0,4)] 5 :=
  ask [(0,1), (0,4), (0,4)] 1 1 node491 node493
private theorem node495 : Cert [(0,1), (0,6), (0,6)] 6 :=
  ask [(0,1), (0,6), (0,6)] 2 4 node490 node494
private theorem node496 : Cert [(0,6), (0,6), (0,6)] 7 :=
  ask [(0,6), (0,6), (0,6)] 0 1 (move 2 node233) node495
private theorem node497 : Cert [(0,0), (0,6), (0,6), (0,6)] 7 :=
  combine (point 1) node496
private theorem node498 : Cert [(0,6), (0,6), (0,6), (0,6)] 9 :=
  ask [(0,6), (0,6), (0,6), (0,6)] 0 0 (move 1 node487) node497
private theorem node499 : Cert [(0,6), (0,6), (0,6), (0,6), (6,9)] 11 :=
  combine node498 (move 6 node43)
private theorem node500 : Cert [(0,9), (0,9), (0,9), (0,9), (6,9)] 12 :=
  ask [(0,9), (0,9), (0,9), (0,9), (6,9)] 3 6 node481 node499
private theorem node501 : Cert [(0,9), (0,9), (0,9), (0,9), (6,9), (9,9)] 12 :=
  combine node500 (move 9 (point 1))
private theorem node502 : Cert [(0,2), (0,2), (3,4), (3,4)] 5 :=
  combine node31 (move 3 node6)
private theorem node503 : Cert [(0,4), (0,4), (3,4), (3,4)] 6 :=
  ask [(0,4), (0,4), (3,4), (3,4)] 1 2 node112 node502
private theorem node504 : Cert [(0,6), (0,6), (5,6), (5,6)] 7 :=
  ask [(0,6), (0,6), (5,6), (5,6)] 0 1 (move 2 node503) node229
private theorem node505 : Cert [(0,4), (0,4), (0,4), (5,6)] 7 :=
  combine node233 (move 5 node4)
private theorem node506 : Cert [(0,6), (0,6), (0,6), (5,6)] 8 :=
  ask [(0,6), (0,6), (0,6), (5,6)] 2 4 node504 node505
private theorem node507 : Cert [(0,6), (0,6), (0,6), (5,6), (6,6)] 8 :=
  combine node506 (move 6 (point 1))
private theorem node508 : Cert [(0,6), (0,6), (0,6), (5,6), (6,6), (6,6)] 8 :=
  combine node507 (move 6 (point 1))
private theorem node509 : Cert [(0,5), (0,5), (0,5), (5,5)] 7 :=
  combine node485 (move 5 (point 1))
private theorem node510 : Cert [(0,5), (0,5), (0,5), (5,5), (5,5)] 7 :=
  combine node509 (move 5 (point 1))
private theorem node511 : Cert [(0,5), (0,5), (0,5), (5,5), (5,5), (5,6)] 8 :=
  combine node510 (move 5 node4)
private theorem node512 : Cert [(0,6), (0,6), (0,6), (5,6), (5,6), (5,6)] 9 :=
  ask [(0,6), (0,6), (0,6), (5,6), (5,6), (5,6)] 4 5 node508 node511
private theorem node513 : Cert [(0,1), (3,8), (3,8), (7,8), (7,8), (7,8)] 8 :=
  combine node4 (move 3 node159)
private theorem node514 : Cert [(0,1), (0,2), (5,8), (7,8)] 6 :=
  combine node66 (move 5 node46)
private theorem node515 : Cert [(0,1), (0,2), (0,4), (7,8)] 6 :=
  combine node271 (move 7 node4)
private theorem node516 : Cert [(0,1), (0,2), (0,8), (7,8)] 7 :=
  ask [(0,1), (0,2), (0,8), (7,8)] 2 4 node514 node515
private theorem node517 : Cert [(0,1), (0,2), (0,8), (7,8), (8,8)] 7 :=
  combine node516 (move 8 (point 1))
private theorem node518 : Cert [(0,1), (0,2), (0,8), (7,8), (8,8), (8,8)] 7 :=
  combine node517 (move 8 (point 1))
private theorem node519 : Cert [(0,1), (0,2), (0,7), (7,7)] 6 :=
  combine node272 (move 7 (point 1))
private theorem node520 : Cert [(0,1), (0,2), (0,7), (7,7), (7,7)] 6 :=
  combine node519 (move 7 (point 1))
private theorem node521 : Cert [(0,1), (0,2), (0,7), (7,7), (7,7), (7,8)] 7 :=
  combine node520 (move 7 node4)
private theorem node522 : Cert [(0,1), (0,2), (0,8), (7,8), (7,8), (7,8)] 8 :=
  ask [(0,1), (0,2), (0,8), (7,8), (7,8), (7,8)] 4 7 node518 node521
private theorem node523 : Cert [(0,1), (0,8), (0,8), (7,8), (7,8), (7,8)] 9 :=
  ask [(0,1), (0,8), (0,8), (7,8), (7,8), (7,8)] 1 2 node513 node522
private theorem node524 : Cert [(0,8), (0,8), (0,8), (7,8), (7,8), (7,8)] 10 :=
  ask [(0,8), (0,8), (0,8), (7,8), (7,8), (7,8)] 0 1 (move 2 node512) node523
private theorem node525 : Cert [(0,6), (0,6), (0,6), (6,6)] 7 :=
  combine node496 (move 6 (point 1))
private theorem node526 : Cert [(0,6), (0,6), (0,6), (6,6), (6,8), (6,8)] 10 :=
  combine node525 (move 6 node31)
private theorem node527 : Cert [(0,8), (0,8), (0,8), (6,8), (6,8), (6,8)] 11 :=
  ask [(0,8), (0,8), (0,8), (6,8), (6,8), (6,8)] 3 6 node524 node526
private theorem node528 : Cert [(0,5), (0,5), (0,5), (0,5), (6,8), (6,8)] 11 :=
  combine node487 (move 6 node31)
private theorem node529 : Cert [(0,8), (0,8), (0,8), (0,8), (6,8), (6,8)] 12 :=
  ask [(0,8), (0,8), (0,8), (0,8), (6,8), (6,8)] 3 5 node527 node528
private theorem node530 : Cert [(0,9), (0,9), (0,9), (0,9), (6,9), (6,9)] 13 :=
  ask [(0,9), (0,9), (0,9), (0,9), (6,9), (6,9)] 5 8 node501 node529
private theorem node531 : Cert [(0,9), (0,9), (0,9), (0,9), (6,9), (6,9), (10,13), (10,13)] 17 :=
  combine node530 (move 10 node79)
private theorem node532 : Cert [(0,9), (0,9), (0,9), (0,9), (6,9), (6,9), (9,9)] 13 :=
  combine node530 (move 9 (point 1))
private theorem node533 : Cert [(0,9), (0,9), (0,9), (0,9), (6,9), (6,9), (9,9), (9,13)] 16 :=
  combine node532 (move 9 node105)
private theorem node534 : Cert [(0,3), (0,3), (3,3)] 4 :=
  combine node79 (move 3 (point 1))
private theorem node535 : Cert [(0,3), (0,3), (3,3), (3,3)] 4 :=
  combine node534 (move 3 (point 1))
private theorem node536 : Cert [(0,2), (0,2), (2,2), (2,3)] 4 :=
  combine node31 (move 2 node5)
private theorem node537 : Cert [(0,3), (0,3), (2,3), (2,3)] 5 :=
  ask [(0,3), (0,3), (2,3), (2,3)] 2 2 node535 node536
private theorem node538 : Cert [(0,1), (3,5), (4,5), (4,5)] 4 :=
  combine node4 (move 3 node129)
private theorem node539 : Cert [(0,1), (0,2), (4,5), (4,5)] 5 :=
  combine node66 (move 4 node6)
private theorem node540 : Cert [(0,1), (0,5), (4,5), (4,5)] 6 :=
  ask [(0,1), (0,5), (4,5), (4,5)] 1 2 node538 node539
private theorem node541 : Cert [(0,5), (0,5), (4,5), (4,5)] 7 :=
  ask [(0,5), (0,5), (4,5), (4,5)] 0 1 (move 2 node537) node540
private theorem node542 : Cert [(0,5), (0,5), (4,5), (4,5), (5,5)] 7 :=
  combine node541 (move 5 (point 1))
private theorem node543 : Cert [(0,5), (0,5), (4,5), (4,5), (5,5), (5,5)] 7 :=
  combine node542 (move 5 (point 1))
private theorem node544 : Cert [(0,5), (0,5), (4,5), (4,5), (5,5), (5,5), (5,5)] 7 :=
  combine node543 (move 5 (point 1))
private theorem node545 : Cert [(0,4), (0,4), (4,4), (4,4), (4,4)] 5 :=
  combine node157 (move 4 (point 1))
private theorem node546 : Cert [(0,4), (0,4), (4,4), (4,4), (4,4), (4,5), (4,5)] 7 :=
  combine node545 (move 4 node6)
private theorem node547 : Cert [(0,5), (0,5), (4,5), (4,5), (4,5), (4,5), (4,5)] 8 :=
  ask [(0,5), (0,5), (4,5), (4,5), (4,5), (4,5), (4,5)] 4 4 node544 node546
private theorem node548 : Cert [(0,2), (3,8), (7,8), (7,8), (7,8), (7,8), (7,8)] 8 :=
  combine node29 (move 3 node408)
private theorem node549 : Cert [(0,8), (3,8), (7,8), (7,8), (7,8), (7,8), (7,8)] 9 :=
  ask [(0,8), (3,8), (7,8), (7,8), (7,8), (7,8), (7,8)] 0 2 (move 3 node547) node548
private theorem node550 : Cert [(0,2), (3,6)] 4 :=
  combine node29 (move 3 node43)
private theorem node551 : Cert [(0,6), (3,6)] 5 :=
  ask [(0,6), (3,6)] 0 2 (move 3 node79) node550
private theorem node552 : Cert [(0,6), (3,6), (6,6)] 5 :=
  combine node551 (move 6 (point 1))
private theorem node553 : Cert [(0,6), (3,6), (6,6), (6,8), (7,8), (7,8), (7,8)] 9 :=
  combine node552 (move 6 node414)
private theorem node554 : Cert [(0,8), (3,8), (6,8), (6,8), (7,8), (7,8), (7,8)] 10 :=
  ask [(0,8), (3,8), (6,8), (6,8), (7,8), (7,8), (7,8)] 2 6 node549 node553
private theorem node555 : Cert [(0,5), (4,5), (4,5), (4,8), (8,8)] 7 :=
  combine node289 (move 8 (point 1))
private theorem node556 : Cert [(0,1), (1,1), (1,1), (1,3)] 3 :=
  combine node4 (move 1 node59)
private theorem node557 : Cert [(0,1), (0,3)] 3 :=
  ask [(0,1), (0,3)] 0 0 (move 1 node30) node78
private theorem node558 : Cert [(0,0), (0,1), (0,3)] 3 :=
  combine (point 1) node557
private theorem node559 : Cert [(0,0), (0,0), (0,1), (0,3)] 3 :=
  combine (point 1) node558
private theorem node560 : Cert [(0,1), (0,1), (0,1), (0,3)] 4 :=
  ask [(0,1), (0,1), (0,1), (0,3)] 1 0 node556 node559
private theorem node561 : Cert [(0,0), (0,0), (0,3)] 2 :=
  combine (point 1) node78
private theorem node562 : Cert [(0,1), (0,1), (0,3)] 4 :=
  ask [(0,1), (0,1), (0,3)] 1 0 node378 node561
private theorem node563 : Cert [(0,0), (1,2), (1,2), (1,4)] 4 :=
  combine (point 1) (move 1 node562)
private theorem node564 : Cert [(0,2), (1,2), (1,2), (1,4)] 5 :=
  ask [(0,2), (1,2), (1,2), (1,4)] 0 0 (move 1 node560) node563
private theorem node565 : Cert [(0,2), (4,5), (4,5), (4,7)] 6 :=
  combine node29 (move 4 node562)
private theorem node566 : Cert [(0,5), (4,5), (4,5), (4,7)] 7 :=
  ask [(0,5), (4,5), (4,5), (4,7)] 0 2 (move 3 node564) node565
private theorem node567 : Cert [(0,5), (4,5), (4,5), (4,7), (7,7)] 7 :=
  combine node566 (move 7 (point 1))
private theorem node568 : Cert [(0,5), (4,5), (4,5), (4,8), (7,8)] 8 :=
  ask [(0,5), (4,5), (4,5), (4,8), (7,8)] 4 7 node555 node567
private theorem node569 : Cert [(0,5), (4,5), (4,5), (4,8), (7,8), (8,8)] 8 :=
  combine node568 (move 8 (point 1))
private theorem node570 : Cert [(0,5), (4,5), (4,5), (4,8), (7,8), (8,8), (8,8)] 8 :=
  combine node569 (move 8 (point 1))
private theorem node571 : Cert [(0,5), (4,5), (4,5), (4,7), (7,7), (7,7)] 7 :=
  combine node567 (move 7 (point 1))
private theorem node572 : Cert [(0,5), (4,5), (4,5), (4,7), (7,7), (7,7), (7,8)] 8 :=
  combine node571 (move 7 node4)
private theorem node573 : Cert [(0,5), (4,5), (4,5), (4,8), (7,8), (7,8), (7,8)] 9 :=
  ask [(0,5), (4,5), (4,5), (4,8), (7,8), (7,8), (7,8)] 5 7 node570 node572
private theorem node574 : Cert [(0,1), (0,4)] 4 :=
  ask [(0,1), (0,4)] 0 0 (move 1 node78) node154
private theorem node575 : Cert [(0,2), (0,5)] 5 :=
  ask [(0,2), (0,5)] 0 0 (move 1 node574) node258
private theorem node576 : Cert [(0,2), (0,5), (5,5)] 5 :=
  combine node575 (move 5 (point 1))
private theorem node577 : Cert [(0,2), (3,4)] 3 :=
  combine node29 (move 3 node4)
private theorem node578 : Cert [(0,2), (0,4)] 4 :=
  ask [(0,2), (0,4)] 1 2 node577 node31
private theorem node579 : Cert [(0,2), (0,4), (4,4)] 4 :=
  combine node578 (move 4 (point 1))
private theorem node580 : Cert [(0,2), (0,5), (4,5)] 6 :=
  ask [(0,2), (0,5), (4,5)] 2 4 node576 node579
private theorem node581 : Cert [(0,2), (0,5), (4,5), (5,5)] 6 :=
  combine node580 (move 5 (point 1))
private theorem node582 : Cert [(0,2), (0,5), (4,5), (5,5), (5,5)] 6 :=
  combine node581 (move 5 (point 1))
private theorem node583 : Cert [(0,2), (0,4), (4,4), (4,4)] 4 :=
  combine node579 (move 4 (point 1))
private theorem node584 : Cert [(0,2), (0,4), (4,4), (4,4), (4,5)] 5 :=
  combine node583 (move 4 node4)
private theorem node585 : Cert [(0,2), (0,5), (4,5), (4,5), (4,5)] 7 :=
  ask [(0,2), (0,5), (4,5), (4,5), (4,5)] 3 4 node582 node584
private theorem node586 : Cert [(0,3), (3,3), (3,5), (3,8), (7,8), (7,8), (7,8)] 9 :=
  combine node44 (move 3 node585)
private theorem node587 : Cert [(0,5), (3,5), (3,5), (3,8), (7,8), (7,8), (7,8)] 10 :=
  ask [(0,5), (3,5), (3,5), (3,8), (7,8), (7,8), (7,8)] 1 3 node573 node586
private theorem node588 : Cert [(0,8), (3,8), (3,8), (3,8), (7,8), (7,8), (7,8)] 11 :=
  ask [(0,8), (3,8), (3,8), (3,8), (7,8), (7,8), (7,8)] 2 5 node554 node587
private theorem node589 : Cert [(0,5), (3,5)] 5 :=
  ask [(0,5), (3,5)] 1 4 node137 node107
private theorem node590 : Cert [(0,5), (3,5), (5,5)] 5 :=
  combine node589 (move 5 (point 1))
private theorem node591 : Cert [(0,5), (3,5), (3,5)] 6 :=
  ask [(0,5), (3,5), (3,5)] 2 4 node590 node318
private theorem node592 : Cert [(0,6), (3,6), (3,6)] 7 :=
  ask [(0,6), (3,6), (3,6)] 2 5 node552 node591
private theorem node593 : Cert [(0,6), (3,6), (3,6), (6,6)] 7 :=
  combine node592 (move 6 (point 1))
private theorem node594 : Cert [(0,6), (3,6), (3,6), (3,6)] 8 :=
  ask [(0,6), (3,6), (3,6), (3,6)] 3 5 node593 node145
private theorem node595 : Cert [(0,6), (3,6), (3,6), (3,6), (6,6)] 8 :=
  combine node594 (move 6 (point 1))
private theorem node596 : Cert [(0,6), (3,6), (3,6), (3,6), (6,6), (6,8), (6,8)] 11 :=
  combine node595 (move 6 node31)
private theorem node597 : Cert [(0,8), (3,8), (3,8), (3,8), (6,8), (6,8), (6,8)] 12 :=
  ask [(0,8), (3,8), (3,8), (3,8), (6,8), (6,8), (6,8)] 4 6 node588 node596
private theorem node598 : Cert [(0,8), (3,8), (3,8), (3,8), (6,8), (6,8), (6,8), (11,13)] 14 :=
  combine node597 (move 11 node29)
private theorem node599 : Cert [(0,2), (0,2), (2,2)] 3 :=
  combine node31 (move 2 (point 1))
private theorem node600 : Cert [(0,2), (0,2), (2,2), (2,2)] 3 :=
  combine node599 (move 2 (point 1))
private theorem node601 : Cert [(0,1), (0,1), (0,1), (1,2)] 3 :=
  combine node11 (move 1 node4)
private theorem node602 : Cert [(0,2), (0,2), (0,2), (1,2)] 4 :=
  ask [(0,2), (0,2), (0,2), (1,2)] 2 1 node600 node601
private theorem node603 : Cert [(0,0), (0,3), (2,3)] 3 :=
  combine (point 1) node46
private theorem node604 : Cert [(0,3), (0,3), (2,3)] 5 :=
  ask [(0,3), (0,3), (2,3)] 0 0 (move 1 node458) node603
private theorem node605 : Cert [(0,0), (0,3), (0,3), (2,3)] 5 :=
  combine (point 1) node604
private theorem node606 : Cert [(0,3), (0,3), (0,3), (2,3)] 6 :=
  ask [(0,3), (0,3), (0,3), (2,3)] 0 0 (move 1 node602) node605
private theorem node607 : Cert [(0,1), (2,5), (2,5), (4,5)] 6 :=
  combine node4 (move 2 node604)
private theorem node608 : Cert [(0,5), (2,5), (2,5), (4,5)] 7 :=
  ask [(0,5), (2,5), (2,5), (4,5)] 0 1 (move 2 node606) node607
private theorem node609 : Cert [(0,2), (5,8), (5,8), (7,8)] 7 :=
  combine node29 (move 5 node604)
private theorem node610 : Cert [(0,8), (5,8), (5,8), (7,8)] 8 :=
  ask [(0,8), (5,8), (5,8), (7,8)] 0 2 (move 3 node608) node609
private theorem node611 : Cert [(0,8), (5,8), (5,8), (7,8), (8,8)] 8 :=
  combine node610 (move 8 (point 1))
private theorem node612 : Cert [(0,8), (5,8), (5,8), (7,8), (8,8), (8,8)] 8 :=
  combine node611 (move 8 (point 1))
private theorem node613 : Cert [(0,8), (5,8), (5,8), (7,8), (8,8), (8,8), (8,8)] 8 :=
  combine node612 (move 8 (point 1))
private theorem node614 : Cert [(0,8), (5,8), (5,8), (7,8), (8,8), (8,8), (8,8), (8,10)] 10 :=
  combine node613 (move 8 node29)
private theorem node615 : Cert [(0,7), (5,7), (5,7)] 6 :=
  ask [(0,7), (5,7), (5,7)] 2 6 node347 node227
private theorem node616 : Cert [(0,7), (5,7), (5,7), (7,7)] 6 :=
  combine node615 (move 7 (point 1))
private theorem node617 : Cert [(0,7), (5,7), (5,7), (7,7), (7,7)] 6 :=
  combine node616 (move 7 (point 1))
private theorem node618 : Cert [(0,7), (5,7), (5,7), (7,7), (7,7), (7,8), (7,8), (7,10)] 10 :=
  combine node617 (move 7 node562)
private theorem node619 : Cert [(0,8), (5,8), (5,8), (7,8), (7,8), (7,8), (7,8), (7,10)] 11 :=
  ask [(0,8), (5,8), (5,8), (7,8), (7,8), (7,8), (7,8), (7,10)] 4 7 node614 node618
private theorem node620 : Cert [(0,0), (0,0), (0,0), (0,2)] 2 :=
  combine (point 1) node59
private theorem node621 : Cert [(0,1), (0,1), (1,1), (1,1), (1,1), (1,3)] 4 :=
  combine node6 (move 1 node620)
private theorem node622 : Cert [(0,0), (0,1), (0,1), (0,3)] 4 :=
  combine (point 1) node562
private theorem node623 : Cert [(0,0), (0,0), (0,1), (0,1), (0,3)] 4 :=
  combine (point 1) node622
private theorem node624 : Cert [(0,0), (0,0), (0,0), (0,1), (0,1), (0,3)] 4 :=
  combine (point 1) node623
private theorem node625 : Cert [(0,1), (0,1), (0,1), (0,1), (0,1), (0,3)] 5 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,1), (0,3)] 2 0 node621 node624
private theorem node626 : Cert [(0,1), (0,1), (1,1), (1,1), (1,3)] 4 :=
  combine node6 (move 1 node59)
private theorem node627 : Cert [(0,0), (0,0), (0,0), (0,1), (0,3)] 3 :=
  combine (point 1) node559
private theorem node628 : Cert [(0,1), (0,1), (0,1), (0,1), (0,3)] 5 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,3)] 2 0 node626 node627
private theorem node629 : Cert [(0,0), (1,2), (1,2), (1,2), (1,2), (1,4)] 5 :=
  combine (point 1) (move 1 node628)
private theorem node630 : Cert [(0,2), (1,2), (1,2), (1,2), (1,2), (1,4)] 6 :=
  ask [(0,2), (1,2), (1,2), (1,2), (1,2), (1,4)] 0 0 (move 1 node625) node629
private theorem node631 : Cert [(0,1), (3,4), (3,4), (3,4), (3,4), (3,6)] 6 :=
  combine node4 (move 3 node628)
private theorem node632 : Cert [(0,4), (3,4), (3,4), (3,4), (3,4), (3,6)] 7 :=
  ask [(0,4), (3,4), (3,4), (3,4), (3,4), (3,6)] 0 1 (move 2 node630) node631
private theorem node633 : Cert [(0,4), (4,4), (4,8), (7,8), (7,8), (7,8), (7,8), (7,10)] 10 :=
  combine node106 (move 4 node632)
private theorem node634 : Cert [(0,5), (4,5), (4,5), (5,5), (5,5), (5,7)] 7 :=
  combine node404 (move 5 node29)
private theorem node635 : Cert [(0,4), (4,4), (4,4), (4,4), (4,5), (4,7)] 6 :=
  combine node406 (move 4 node557)
private theorem node636 : Cert [(0,5), (4,5), (4,5), (4,5), (4,5), (4,7)] 8 :=
  ask [(0,5), (4,5), (4,5), (4,5), (4,5), (4,7)] 3 4 node634 node635
private theorem node637 : Cert [(0,3), (3,3), (3,8), (7,8), (7,8), (7,8), (7,8), (7,10)] 10 :=
  combine node44 (move 3 node636)
private theorem node638 : Cert [(0,4), (3,4), (3,8), (7,8), (7,8), (7,8), (7,8), (7,10)] 11 :=
  ask [(0,4), (3,4), (3,8), (7,8), (7,8), (7,8), (7,8), (7,10)] 1 3 node633 node637
private theorem node639 : Cert [(0,8), (3,8), (3,8), (7,8), (7,8), (7,8), (7,8), (7,10)] 12 :=
  ask [(0,8), (3,8), (3,8), (7,8), (7,8), (7,8), (7,8), (7,10)] 1 4 node619 node638
private theorem node640 : Cert [(0,6), (3,6), (3,6), (3,6), (7,8), (7,8), (7,8), (7,10)] 12 :=
  combine node594 (move 7 node560)
private theorem node641 : Cert [(0,8), (3,8), (3,8), (3,8), (7,8), (7,8), (7,8), (7,10)] 13 :=
  ask [(0,8), (3,8), (3,8), (3,8), (7,8), (7,8), (7,8), (7,10)] 3 6 node639 node640
private theorem node642 : Cert [(0,0), (0,2), (0,4)] 4 :=
  combine (point 1) node578
private theorem node643 : Cert [(0,2), (0,2), (0,4)] 5 :=
  ask [(0,2), (0,2), (0,4)] 0 0 (move 1 node562) node642
private theorem node644 : Cert [(0,6), (3,6), (3,6), (3,6), (6,6), (6,8), (6,8), (6,10)] 13 :=
  combine node595 (move 6 node643)
private theorem node645 : Cert [(0,8), (3,8), (3,8), (3,8), (6,8), (6,8), (6,8), (6,10)] 14 :=
  ask [(0,8), (3,8), (3,8), (3,8), (6,8), (6,8), (6,8), (6,10)] 4 6 node641 node644
private theorem node646 : Cert [(0,8), (3,8), (3,8), (3,8), (6,8), (6,8), (6,8), (6,13)] 15 :=
  ask [(0,8), (3,8), (3,8), (3,8), (6,8), (6,8), (6,8), (6,13)] 7 10 node598 node645
private theorem node647 : Cert [(0,0), (1,3), (2,3)] 3 :=
  combine (point 1) (move 1 node21)
private theorem node648 : Cert [(0,3), (1,3), (2,3)] 5 :=
  ask [(0,3), (1,3), (2,3)] 0 0 (move 1 node458) node647
private theorem node649 : Cert [(0,3), (1,3), (2,3), (3,3)] 5 :=
  combine node648 (move 3 (point 1))
private theorem node650 : Cert [(0,3), (1,3), (2,3), (3,3), (3,3)] 5 :=
  combine node649 (move 3 (point 1))
private theorem node651 : Cert [(0,3), (1,3), (2,3), (2,3), (2,3)] 6 :=
  ask [(0,3), (1,3), (2,3), (2,3), (2,3)] 3 2 node650 node333
private theorem node652 : Cert [(0,1), (0,1), (4,7), (5,7), (6,7), (6,7), (6,7)] 8 :=
  combine node6 (move 4 node651)
private theorem node653 : Cert [(0,1), (0,1), (0,3), (5,7), (6,7), (6,7), (6,7)] 8 :=
  combine node562 (move 5 node414)
private theorem node654 : Cert [(0,1), (0,1), (0,7), (5,7), (6,7), (6,7), (6,7)] 9 :=
  ask [(0,1), (0,1), (0,7), (5,7), (6,7), (6,7), (6,7)] 2 3 node652 node653
private theorem node655 : Cert [(0,2), (4,8), (6,8), (7,8), (7,8), (7,8)] 8 :=
  combine node29 (move 4 node463)
private theorem node656 : Cert [(0,2), (0,3), (6,8), (7,8), (7,8), (7,8)] 8 :=
  combine node208 (move 6 node414)
private theorem node657 : Cert [(0,2), (0,8), (6,8), (7,8), (7,8), (7,8)] 9 :=
  ask [(0,2), (0,8), (6,8), (7,8), (7,8), (7,8)] 1 3 node655 node656
private theorem node658 : Cert [(0,0), (0,2), (0,8), (6,8), (7,8), (7,8), (7,8)] 9 :=
  combine (point 1) node657
private theorem node659 : Cert [(0,2), (0,2), (0,8), (6,8), (7,8), (7,8), (7,8)] 10 :=
  ask [(0,2), (0,2), (0,8), (6,8), (7,8), (7,8), (7,8)] 0 0 (move 1 node654) node658
private theorem node660 : Cert [(0,2), (0,2), (0,8), (6,8), (7,8), (7,8), (7,8), (11,13)] 12 :=
  combine node659 (move 11 node29)
private theorem node661 : Cert [(0,1), (0,1), (4,7), (5,7), (6,7)] 7 :=
  combine node6 (move 4 node648)
private theorem node662 : Cert [(0,1), (0,1), (0,3), (5,7), (6,7)] 7 :=
  combine node562 (move 5 node21)
private theorem node663 : Cert [(0,1), (0,1), (0,7), (5,7), (6,7)] 8 :=
  ask [(0,1), (0,1), (0,7), (5,7), (6,7)] 2 3 node661 node662
private theorem node664 : Cert [(0,1), (0,1), (0,7), (5,7), (6,7), (7,7), (7,7), (7,9)] 10 :=
  combine node663 (move 7 node59)
private theorem node665 : Cert [(0,1), (0,1), (4,6)] 4 :=
  combine node6 (move 4 node29)
private theorem node666 : Cert [(0,1), (0,1), (0,6)] 5 :=
  ask [(0,1), (0,1), (0,6)] 2 3 node665 node562
private theorem node667 : Cert [(0,1), (0,1), (0,6), (6,6)] 5 :=
  combine node666 (move 6 (point 1))
private theorem node668 : Cert [(0,1), (0,1), (0,5), (5,5)] 5 :=
  combine node441 (move 5 (point 1))
private theorem node669 : Cert [(0,1), (0,1), (0,6), (5,6)] 6 :=
  ask [(0,1), (0,1), (0,6), (5,6)] 3 5 node667 node668
private theorem node670 : Cert [(0,1), (0,1), (0,6), (5,6), (6,6), (6,6), (6,7), (6,9)] 9 :=
  combine node669 (move 6 node559)
private theorem node671 : Cert [(0,1), (0,1), (0,7), (5,7), (6,7), (6,7), (6,7), (6,9)] 11 :=
  ask [(0,1), (0,1), (0,7), (5,7), (6,7), (6,7), (6,7), (6,9)] 5 6 node664 node670
private theorem node672 : Cert [(0,1), (2,4), (3,4)] 4 :=
  combine node4 (move 2 node21)
private theorem node673 : Cert [(0,4), (2,4), (3,4)] 5 :=
  ask [(0,4), (2,4), (3,4)] 0 1 (move 2 node458) node672
private theorem node674 : Cert [(0,2), (4,8), (6,8), (7,8)] 7 :=
  combine node29 (move 4 node673)
private theorem node675 : Cert [(0,2), (0,3), (6,8), (7,8)] 7 :=
  combine node208 (move 6 node21)
private theorem node676 : Cert [(0,2), (0,8), (6,8), (7,8)] 8 :=
  ask [(0,2), (0,8), (6,8), (7,8)] 1 3 node674 node675
private theorem node677 : Cert [(0,2), (0,8), (6,8), (7,8), (8,8), (8,8), (8,10)] 10 :=
  combine node676 (move 8 node59)
private theorem node678 : Cert [(0,2), (0,7), (7,7)] 5 :=
  combine node264 (move 7 (point 1))
private theorem node679 : Cert [(0,2), (0,6), (6,6)] 5 :=
  combine node442 (move 6 (point 1))
private theorem node680 : Cert [(0,2), (0,7), (6,7)] 6 :=
  ask [(0,2), (0,7), (6,7)] 2 6 node678 node679
private theorem node681 : Cert [(0,2), (0,7), (6,7), (7,7), (7,7), (7,8), (7,10)] 9 :=
  combine node680 (move 7 node559)
private theorem node682 : Cert [(0,2), (0,8), (6,8), (7,8), (7,8), (7,8), (7,10)] 11 :=
  ask [(0,2), (0,8), (6,8), (7,8), (7,8), (7,8), (7,10)] 4 7 node677 node681
private theorem node683 : Cert [(0,0), (0,2), (0,8), (6,8), (7,8), (7,8), (7,8), (7,10)] 11 :=
  combine (point 1) node682
private theorem node684 : Cert [(0,2), (0,2), (0,8), (6,8), (7,8), (7,8), (7,8), (7,10)] 12 :=
  ask [(0,2), (0,2), (0,8), (6,8), (7,8), (7,8), (7,8), (7,10)] 0 0 (move 1 node671) node683
private theorem node685 : Cert [(0,2), (0,2), (0,8), (6,8), (7,8), (7,8), (7,8), (7,13)] 13 :=
  ask [(0,2), (0,2), (0,8), (6,8), (7,8), (7,8), (7,8), (7,13)] 7 10 node660 node684
private theorem node686 : Cert [(0,0), (0,0), (0,5)] 3 :=
  combine (point 1) node258
private theorem node687 : Cert [(0,1), (1,1), (1,1), (1,6)] 4 :=
  combine node4 (move 1 node686)
private theorem node688 : Cert [(0,0), (0,0), (0,1), (0,6)] 4 :=
  combine (point 1) node262
private theorem node689 : Cert [(0,1), (0,1), (0,1), (0,6)] 5 :=
  ask [(0,1), (0,1), (0,1), (0,6)] 1 0 node687 node688
private theorem node690 : Cert [(0,2), (0,2), (0,5), (0,5), (7,8), (7,8), (7,8), (7,13)] 12 :=
  combine node438 (move 7 node689)
private theorem node691 : Cert [(0,2), (0,2), (0,8), (0,8), (7,8), (7,8), (7,8), (7,13)] 14 :=
  ask [(0,2), (0,2), (0,8), (0,8), (7,8), (7,8), (7,8), (7,13)] 3 5 node685 node690
private theorem node692 : Cert [(0,2), (0,2), (3,6), (3,6)] 7 :=
  combine node31 (move 3 node79)
private theorem node693 : Cert [(0,2), (0,2), (2,2), (2,6)] 6 :=
  combine node31 (move 2 node154)
private theorem node694 : Cert [(0,2), (0,2), (0,2), (0,6)] 7 :=
  ask [(0,2), (0,2), (0,2), (0,6)] 2 1 node693 node689
private theorem node695 : Cert [(0,2), (0,2), (0,6), (0,6)] 8 :=
  ask [(0,2), (0,2), (0,6), (0,6)] 2 2 node692 node694
private theorem node696 : Cert [(0,2), (0,2), (0,7)] 6 :=
  ask [(0,2), (0,2), (0,7)] 0 0 (move 1 node666) node265
private theorem node697 : Cert [(0,0), (0,2), (0,2), (0,7)] 6 :=
  combine (point 1) node696
private theorem node698 : Cert [(0,2), (0,2), (0,6), (0,6), (6,6), (6,8), (6,8), (6,13)] 14 :=
  combine node695 (move 6 node697)
private theorem node699 : Cert [(0,2), (0,2), (0,8), (0,8), (6,8), (6,8), (6,8), (6,13)] 15 :=
  ask [(0,2), (0,2), (0,8), (0,8), (6,8), (6,8), (6,8), (6,13)] 4 6 node691 node698
private theorem node700 : Cert [(0,8), (0,8), (0,8), (0,8), (6,8), (6,8), (6,8), (6,13)] 16 :=
  ask [(0,8), (0,8), (0,8), (0,8), (6,8), (6,8), (6,8), (6,13)] 1 2 node646 node699
private theorem node701 : Cert [(0,9), (0,9), (0,9), (0,9), (6,9), (6,9), (6,9), (6,13)] 17 :=
  ask [(0,9), (0,9), (0,9), (0,9), (6,9), (6,9), (6,9), (6,13)] 6 8 node533 node700
private theorem node702 : Cert [(0,9), (0,9), (0,9), (0,9), (6,9), (6,9), (6,13), (6,13)] 18 :=
  ask [(0,9), (0,9), (0,9), (0,9), (6,9), (6,9), (6,13), (6,13)] 6 9 node531 node701
private theorem node703 : Cert [(0,13), (0,13), (0,13), (0,13), (6,13), (6,13), (6,13), (6,13)] 19 :=
  ask [(0,13), (0,13), (0,13), (0,13), (6,13), (6,13), (6,13), (6,13)] 5 9 node456 node702
private theorem node704 : Cert [(0,13), (0,13), (0,13), (0,13), (6,13), (6,13), (6,13), (6,13), (13,13)] 19 :=
  combine node703 (move 13 (point 1))
private theorem node705 : Cert [(0,1), (3,4), (3,4), (3,4), (3,4)] 4 :=
  combine node4 (move 3 node76)
private theorem node706 : Cert [(0,4), (3,4), (3,4), (3,4), (3,4)] 5 :=
  ask [(0,4), (3,4), (3,4), (3,4), (3,4)] 0 1 (move 2 node28) node705
private theorem node707 : Cert [(0,2), (0,2), (3,4), (3,4), (3,4)] 5 :=
  combine node31 (move 3 node11)
private theorem node708 : Cert [(0,4), (0,4), (3,4), (3,4), (3,4)] 6 :=
  ask [(0,4), (0,4), (3,4), (3,4), (3,4)] 1 2 node706 node707
private theorem node709 : Cert [(0,1), (0,6), (5,6), (6,6)] 5 :=
  combine node490 (move 6 (point 1))
private theorem node710 : Cert [(0,1), (0,6), (5,6), (6,6), (6,6)] 5 :=
  combine node709 (move 6 (point 1))
private theorem node711 : Cert [(0,1), (0,5), (5,5)] 4 :=
  combine node433 (move 5 (point 1))
private theorem node712 : Cert [(0,1), (0,5), (5,5), (5,5)] 4 :=
  combine node711 (move 5 (point 1))
private theorem node713 : Cert [(0,1), (0,5), (5,5), (5,5), (5,6)] 5 :=
  combine node712 (move 5 node4)
private theorem node714 : Cert [(0,1), (0,6), (5,6), (5,6), (5,6)] 6 :=
  ask [(0,1), (0,6), (5,6), (5,6), (5,6)] 3 5 node710 node713
private theorem node715 : Cert [(0,6), (0,6), (5,6), (5,6), (5,6)] 7 :=
  ask [(0,6), (0,6), (5,6), (5,6), (5,6)] 0 1 (move 2 node708) node714
private theorem node716 : Cert [(0,4), (0,4), (4,4), (4,6), (4,6)] 8 :=
  combine node156 (move 4 node31)
private theorem node717 : Cert [(0,6), (0,6), (4,6), (4,6), (4,6)] 9 :=
  ask [(0,6), (0,6), (4,6), (4,6), (4,6)] 2 4 node715 node716
private theorem node718 : Cert [(0,6), (0,6), (4,6), (4,6), (4,6), (6,6)] 9 :=
  combine node717 (move 6 (point 1))
private theorem node719 : Cert [(0,6), (0,6), (4,6), (4,6), (4,6), (6,6), (6,6)] 9 :=
  combine node718 (move 6 (point 1))
private theorem node720 : Cert [(0,5), (0,5), (4,5), (5,5), (5,5), (5,5)] 6 :=
  combine node153 (move 5 (point 1))
private theorem node721 : Cert [(0,4), (0,4), (4,4), (4,4), (4,5), (4,5)] 7 :=
  combine node157 (move 4 node6)
private theorem node722 : Cert [(0,5), (0,5), (4,5), (4,5), (4,5), (4,5)] 8 :=
  ask [(0,5), (0,5), (4,5), (4,5), (4,5), (4,5)] 3 4 node720 node721
private theorem node723 : Cert [(0,5), (0,5), (4,5), (4,5), (4,5), (4,5), (6,6)] 8 :=
  combine node722 (move 6 (point 1))
private theorem node724 : Cert [(0,5), (0,5), (4,5), (4,5), (4,5), (4,5), (4,6)] 9 :=
  ask [(0,5), (0,5), (4,5), (4,5), (4,5), (4,5), (4,6)] 6 5 node723 node547
private theorem node725 : Cert [(0,6), (0,6), (4,6), (4,6), (4,6), (4,6), (4,6)] 10 :=
  ask [(0,6), (0,6), (4,6), (4,6), (4,6), (4,6), (4,6)] 5 5 node719 node724
private theorem node726 : Cert [(0,3), (0,3), (3,3), (3,6), (3,6), (3,6), (3,6)] 10 :=
  combine node534 (move 3 node83)
private theorem node727 : Cert [(0,6), (0,6), (3,6), (3,6), (3,6), (3,6), (3,6)] 11 :=
  ask [(0,6), (0,6), (3,6), (3,6), (3,6), (3,6), (3,6)] 2 3 node725 node726
private theorem node728 : Cert [(0,0), (1,4), (1,4), (3,4)] 5 :=
  combine (point 1) (move 1 node604)
private theorem node729 : Cert [(0,4), (1,4), (1,4), (3,4)] 7 :=
  ask [(0,4), (1,4), (1,4), (3,4)] 0 0 (move 1 node606) node728
private theorem node730 : Cert [(0,4), (1,4), (1,4), (3,4), (4,4)] 7 :=
  combine node729 (move 4 (point 1))
private theorem node731 : Cert [(0,4), (1,4), (1,4), (3,4), (4,4), (4,4)] 7 :=
  combine node730 (move 4 (point 1))
private theorem node732 : Cert [(0,3), (1,3), (1,3), (3,3), (3,3), (3,4)] 6 :=
  combine node332 (move 3 node4)
private theorem node733 : Cert [(0,4), (1,4), (1,4), (3,4), (3,4), (3,4)] 8 :=
  ask [(0,4), (1,4), (1,4), (3,4), (3,4), (3,4)] 4 3 node731 node732
private theorem node734 : Cert [(0,0), (0,3), (2,3), (2,3), (2,3)] 4 :=
  combine (point 1) node51
private theorem node735 : Cert [(0,3), (0,3), (2,3), (2,3), (2,3)] 6 :=
  ask [(0,3), (0,3), (2,3), (2,3), (2,3)] 0 0 (move 1 node461) node734
private theorem node736 : Cert [(0,2), (4,7), (4,7), (6,7), (6,7), (6,7)] 8 :=
  combine node29 (move 4 node735)
private theorem node737 : Cert [(0,7), (4,7), (4,7), (6,7), (6,7), (6,7)] 9 :=
  ask [(0,7), (4,7), (4,7), (6,7), (6,7), (6,7)] 0 2 (move 3 node733) node736
private theorem node738 : Cert [(0,0), (0,7), (4,7), (4,7), (6,7), (6,7), (6,7)] 9 :=
  combine (point 1) node737
private theorem node739 : Cert [(0,2), (0,2), (0,2), (2,2)] 4 :=
  combine node33 (move 2 (point 1))
private theorem node740 : Cert [(0,2), (0,2), (0,2), (2,2), (2,2)] 4 :=
  combine node739 (move 2 (point 1))
private theorem node741 : Cert [(0,2), (0,2), (0,2), (2,2), (2,2), (2,2)] 4 :=
  combine node740 (move 2 (point 1))
private theorem node742 : Cert [(0,1), (0,1), (0,1), (1,1)] 2 :=
  combine node11 (move 1 (point 1))
private theorem node743 : Cert [(0,1), (0,1), (0,1), (1,1), (1,2), (1,2)] 4 :=
  combine node742 (move 1 node6)
private theorem node744 : Cert [(0,2), (0,2), (0,2), (1,2), (1,2), (1,2)] 5 :=
  ask [(0,2), (0,2), (0,2), (1,2), (1,2), (1,2)] 3 1 node741 node743
private theorem node745 : Cert [(0,0), (0,3), (0,3), (2,3), (2,3), (2,3)] 6 :=
  combine (point 1) node735
private theorem node746 : Cert [(0,3), (0,3), (0,3), (2,3), (2,3), (2,3)] 7 :=
  ask [(0,3), (0,3), (0,3), (2,3), (2,3), (2,3)] 0 0 (move 1 node744) node745
private theorem node747 : Cert [(0,1), (2,5), (2,5), (4,5), (4,5), (4,5)] 7 :=
  combine node4 (move 2 node735)
private theorem node748 : Cert [(0,5), (2,5), (2,5), (4,5), (4,5), (4,5)] 8 :=
  ask [(0,5), (2,5), (2,5), (4,5), (4,5), (4,5)] 0 1 (move 2 node746) node747
private theorem node749 : Cert [(0,2), (5,8), (5,8), (7,8), (7,8), (7,8)] 8 :=
  combine node29 (move 5 node735)
private theorem node750 : Cert [(0,8), (5,8), (5,8), (7,8), (7,8), (7,8)] 9 :=
  ask [(0,8), (5,8), (5,8), (7,8), (7,8), (7,8)] 0 2 (move 3 node748) node749
private theorem node751 : Cert [(0,0), (0,8), (5,8), (5,8), (7,8), (7,8), (7,8)] 9 :=
  combine (point 1) node750
private theorem node752 : Cert [(0,1), (0,8), (5,8), (5,8), (7,8), (7,8), (7,8)] 10 :=
  ask [(0,1), (0,8), (5,8), (5,8), (7,8), (7,8), (7,8)] 0 0 (move 1 node738) node751
private theorem node753 : Cert [(0,1), (0,6), (5,6), (6,6), (6,6), (6,8)] 7 :=
  combine node490 (move 6 node59)
private theorem node754 : Cert [(0,1), (0,5), (5,5), (5,5), (5,6), (5,8)] 7 :=
  combine node433 (move 5 node559)
private theorem node755 : Cert [(0,1), (0,6), (5,6), (5,6), (5,6), (5,8)] 8 :=
  ask [(0,1), (0,6), (5,6), (5,6), (5,6), (5,8)] 3 5 node753 node754
private theorem node756 : Cert [(0,1), (0,6), (5,6), (5,6), (5,6), (5,8), (8,8)] 8 :=
  combine node755 (move 8 (point 1))
private theorem node757 : Cert [(0,5), (4,5), (5,5), (5,5), (5,6), (5,6)] 6 :=
  combine node140 (move 5 node6)
private theorem node758 : Cert [(0,4), (4,4), (4,4), (4,5), (4,6), (4,6)] 7 :=
  combine node141 (move 4 node270)
private theorem node759 : Cert [(0,5), (4,5), (4,5), (4,5), (4,6), (4,6)] 8 :=
  ask [(0,5), (4,5), (4,5), (4,5), (4,6), (4,6)] 2 4 node757 node758
private theorem node760 : Cert [(0,0), (0,5), (4,5), (4,5), (4,5), (4,6), (4,6)] 8 :=
  combine (point 1) node759
private theorem node761 : Cert [(0,3), (2,3), (3,3), (3,3), (3,4), (3,4)] 5 :=
  combine node48 (move 3 node6)
private theorem node762 : Cert [(0,2), (2,2), (2,2), (2,3), (2,4), (2,4)] 6 :=
  combine node49 (move 2 node270)
private theorem node763 : Cert [(0,3), (2,3), (2,3), (2,3), (2,4), (2,4)] 7 :=
  ask [(0,3), (2,3), (2,3), (2,3), (2,4), (2,4)] 2 2 node761 node762
private theorem node764 : Cert [(0,0), (0,1), (0,2), (0,2)] 4 :=
  combine (point 1) node270
private theorem node765 : Cert [(0,0), (0,0), (0,1), (0,2), (0,2)] 4 :=
  combine (point 1) node764
private theorem node766 : Cert [(0,1), (0,1), (0,1), (0,2), (0,2)] 5 :=
  ask [(0,1), (0,1), (0,1), (0,2), (0,2)] 1 0 node27 node765
private theorem node767 : Cert [(0,2), (5,6), (5,6), (5,6), (5,7), (5,7)] 7 :=
  combine node29 (move 5 node766)
private theorem node768 : Cert [(0,6), (5,6), (5,6), (5,6), (5,7), (5,7)] 8 :=
  ask [(0,6), (5,6), (5,6), (5,6), (5,7), (5,7)] 0 2 (move 3 node763) node767
private theorem node769 : Cert [(0,0), (0,6), (5,6), (5,6), (5,6), (5,7), (5,7)] 8 :=
  combine (point 1) node768
private theorem node770 : Cert [(0,1), (0,6), (5,6), (5,6), (5,6), (5,7), (5,7)] 9 :=
  ask [(0,1), (0,6), (5,6), (5,6), (5,6), (5,7), (5,7)] 0 0 (move 1 node760) node769
private theorem node771 : Cert [(0,1), (0,6), (5,6), (5,6), (5,6), (5,8), (5,8)] 10 :=
  ask [(0,1), (0,6), (5,6), (5,6), (5,6), (5,8), (5,8)] 6 7 node756 node770
private theorem node772 : Cert [(0,1), (0,8), (5,8), (5,8), (5,8), (5,8), (5,8)] 11 :=
  ask [(0,1), (0,8), (5,8), (5,8), (5,8), (5,8), (5,8)] 4 6 node752 node771
private theorem node773 : Cert [(0,8), (0,8), (5,8), (5,8), (5,8), (5,8), (5,8)] 12 :=
  ask [(0,8), (0,8), (5,8), (5,8), (5,8), (5,8), (5,8)] 0 1 (move 2 node727) node772
private theorem node774 : Cert [(0,4), (0,4), (0,4), (5,8), (5,8), (5,8), (5,8)] 12 :=
  combine node233 (move 5 node83)
private theorem node775 : Cert [(0,8), (0,8), (0,8), (5,8), (5,8), (5,8), (5,8)] 13 :=
  ask [(0,8), (0,8), (0,8), (5,8), (5,8), (5,8), (5,8)] 2 4 node773 node774
private theorem node776 : Cert [(0,5), (4,5), (5,5), (5,5), (5,7)] 6 :=
  combine node140 (move 5 node29)
private theorem node777 : Cert [(0,4), (4,4), (4,4), (4,5), (4,7)] 6 :=
  combine node141 (move 4 node557)
private theorem node778 : Cert [(0,5), (4,5), (4,5), (4,5), (4,7)] 7 :=
  ask [(0,5), (4,5), (4,5), (4,5), (4,7)] 2 4 node776 node777
private theorem node779 : Cert [(0,5), (4,5), (4,5), (4,5), (4,7), (7,7)] 7 :=
  combine node778 (move 7 (point 1))
private theorem node780 : Cert [(0,5), (4,5), (4,5), (4,5), (4,7), (4,7)] 9 :=
  ask [(0,5), (4,5), (4,5), (4,5), (4,7), (4,7)] 5 6 node779 node759
private theorem node781 : Cert [(0,7), (4,7), (4,7), (4,7), (4,7), (4,7)] 10 :=
  ask [(0,7), (4,7), (4,7), (4,7), (4,7), (4,7)] 3 5 node737 node780
private theorem node782 : Cert [(0,3), (0,3), (4,7), (4,7), (4,7), (4,7)] 10 :=
  combine node79 (move 4 node83)
private theorem node783 : Cert [(0,7), (0,7), (4,7), (4,7), (4,7), (4,7)] 11 :=
  ask [(0,7), (0,7), (4,7), (4,7), (4,7), (4,7)] 1 3 node781 node782
private theorem node784 : Cert [(0,1), (3,10), (3,10), (7,10), (7,10), (7,10), (7,10)] 12 :=
  combine node4 (move 3 node783)
private theorem node785 : Cert [(0,1), (3,5), (3,5), (3,5), (3,5)] 6 :=
  combine node4 (move 3 node77)
private theorem node786 : Cert [(0,5), (3,5), (3,5), (3,5), (3,5)] 7 :=
  ask [(0,5), (3,5), (3,5), (3,5), (3,5)] 0 1 (move 2 node336) node785
private theorem node787 : Cert [(0,2), (2,2), (2,5), (2,5), (2,5)] 7 :=
  combine node29 (move 2 node82)
private theorem node788 : Cert [(0,5), (2,5), (2,5), (2,5), (2,5)] 8 :=
  ask [(0,5), (2,5), (2,5), (2,5), (2,5)] 1 2 node786 node787
private theorem node789 : Cert [(0,1), (0,2), (5,10), (7,10), (7,10), (7,10), (7,10)] 11 :=
  combine node66 (move 5 node788)
private theorem node790 : Cert [(0,1), (0,2), (0,4), (7,10), (7,10), (7,10), (7,10)] 11 :=
  combine node271 (move 7 node83)
private theorem node791 : Cert [(0,1), (0,2), (0,10), (7,10), (7,10), (7,10), (7,10)] 12 :=
  ask [(0,1), (0,2), (0,10), (7,10), (7,10), (7,10), (7,10)] 2 4 node789 node790
private theorem node792 : Cert [(0,1), (0,10), (0,10), (7,10), (7,10), (7,10), (7,10)] 13 :=
  ask [(0,1), (0,10), (0,10), (7,10), (7,10), (7,10), (7,10)] 1 2 node784 node791
private theorem node793 : Cert [(0,10), (0,10), (0,10), (7,10), (7,10), (7,10), (7,10)] 14 :=
  ask [(0,10), (0,10), (0,10), (7,10), (7,10), (7,10), (7,10)] 0 1 (move 2 node775) node792
private theorem node794 : Cert [(0,6), (0,6), (0,6), (0,6), (7,10), (7,10), (7,10)] 14 :=
  combine node498 (move 7 node81)
private theorem node795 : Cert [(0,10), (0,10), (0,10), (0,10), (7,10), (7,10), (7,10)] 15 :=
  ask [(0,10), (0,10), (0,10), (0,10), (7,10), (7,10), (7,10)] 3 6 node793 node794
private theorem node796 : Cert [(0,4), (4,4), (4,7)] 5 :=
  combine node105 (move 4 node78)
private theorem node797 : Cert [(0,3), (3,3), (3,7)] 5 :=
  combine node43 (move 3 node154)
private theorem node798 : Cert [(0,4), (3,4), (3,7)] 6 :=
  ask [(0,4), (3,4), (3,7)] 1 3 node796 node797
private theorem node799 : Cert [(0,7), (3,7), (3,7)] 7 :=
  ask [(0,7), (3,7), (3,7)] 1 4 node615 node798
private theorem node800 : Cert [(0,7), (3,7), (3,7), (7,7)] 7 :=
  combine node799 (move 7 (point 1))
private theorem node801 : Cert [(0,3), (3,3), (3,5), (4,5)] 5 :=
  combine node44 (move 3 node21)
private theorem node802 : Cert [(0,5), (3,5), (3,5), (4,5)] 6 :=
  ask [(0,5), (3,5), (3,5), (4,5)] 1 3 node143 node801
private theorem node803 : Cert [(0,6), (3,6), (3,6), (4,6)] 8 :=
  ask [(0,6), (3,6), (3,6), (4,6)] 3 5 node593 node802
private theorem node804 : Cert [(0,7), (3,7), (3,7), (4,7)] 9 :=
  ask [(0,7), (3,7), (3,7), (4,7)] 3 6 node800 node803
private theorem node805 : Cert [(0,7), (3,7), (3,7), (4,7), (7,7)] 9 :=
  combine node804 (move 7 (point 1))
private theorem node806 : Cert [(0,7), (3,7), (3,7), (4,7), (4,7)] 10 :=
  ask [(0,7), (3,7), (3,7), (4,7), (4,7)] 4 6 node805 node376
private theorem node807 : Cert [(0,1), (5,12), (8,12), (8,12), (9,12), (9,12)] 11 :=
  combine node4 (move 5 node806)
private theorem node808 : Cert [(0,0), (0,4), (1,4), (1,4)] 6 :=
  combine (point 1) node449
private theorem node809 : Cert [(0,4), (0,4), (1,4), (1,4)] 7 :=
  ask [(0,4), (0,4), (1,4), (1,4)] 0 0 (move 1 node83) node808
private theorem node810 : Cert [(0,1), (0,4), (8,12), (8,12), (9,12), (9,12)] 11 :=
  combine node574 (move 8 node809)
private theorem node811 : Cert [(0,1), (0,12), (8,12), (8,12), (9,12), (9,12)] 12 :=
  ask [(0,1), (0,12), (8,12), (8,12), (9,12), (9,12)] 1 4 node807 node810
private theorem node812 : Cert [(0,3), (3,3), (3,8), (5,8), (5,8)] 8 :=
  combine node44 (move 3 node103)
private theorem node813 : Cert [(0,2), (2,2), (2,8), (5,8), (5,8)] 9 :=
  combine node45 (move 2 node592)
private theorem node814 : Cert [(0,3), (2,3), (2,8), (5,8), (5,8)] 10 :=
  ask [(0,3), (2,3), (2,8), (5,8), (5,8)] 1 2 node812 node813
private theorem node815 : Cert [(0,1), (4,7), (6,7), (6,12), (9,12), (9,12)] 11 :=
  combine node4 (move 4 node814)
private theorem node816 : Cert [(0,0), (0,5), (2,5), (2,5)] 6 :=
  combine (point 1) node103
private theorem node817 : Cert [(0,0), (0,6), (3,6), (3,6)] 7 :=
  combine (point 1) node592
private theorem node818 : Cert [(0,1), (0,6), (3,6), (3,6)] 8 :=
  ask [(0,1), (0,6), (3,6), (3,6)] 0 0 (move 1 node816) node817
private theorem node819 : Cert [(0,1), (0,3), (6,7), (6,12), (9,12), (9,12)] 11 :=
  combine node557 (move 6 node818)
private theorem node820 : Cert [(0,1), (0,7), (6,7), (6,12), (9,12), (9,12)] 12 :=
  ask [(0,1), (0,7), (6,7), (6,12), (9,12), (9,12)] 1 3 node815 node819
private theorem node821 : Cert [(0,1), (0,12), (6,12), (6,12), (9,12), (9,12)] 13 :=
  ask [(0,1), (0,12), (6,12), (6,12), (9,12), (9,12)] 2 7 node811 node820
private theorem node822 : Cert [(0,1), (0,1), (4,8), (5,8), (5,8)] 8 :=
  combine node6 (move 4 node449)
private theorem node823 : Cert [(0,1), (0,1), (0,3), (5,8), (5,8)] 8 :=
  combine node562 (move 5 node79)
private theorem node824 : Cert [(0,1), (0,1), (0,8), (5,8), (5,8)] 9 :=
  ask [(0,1), (0,1), (0,8), (5,8), (5,8)] 2 3 node822 node823
private theorem node825 : Cert [(0,2), (4,9), (6,9), (6,9)] 8 :=
  combine node29 (move 4 node103)
private theorem node826 : Cert [(0,2), (0,3), (6,9), (6,9)] 8 :=
  combine node208 (move 6 node79)
private theorem node827 : Cert [(0,2), (0,9), (6,9), (6,9)] 9 :=
  ask [(0,2), (0,9), (6,9), (6,9)] 1 3 node825 node826
private theorem node828 : Cert [(0,0), (0,2), (0,9), (6,9), (6,9)] 9 :=
  combine (point 1) node827
private theorem node829 : Cert [(0,2), (0,2), (0,9), (6,9), (6,9)] 10 :=
  ask [(0,2), (0,2), (0,9), (6,9), (6,9)] 0 0 (move 1 node824) node828
private theorem node830 : Cert [(0,3), (5,10), (7,10), (7,10)] 8 :=
  combine node43 (move 5 node103)
private theorem node831 : Cert [(0,3), (3,4)] 3 :=
  combine node43 (move 3 node4)
private theorem node832 : Cert [(0,3), (0,4)] 4 :=
  ask [(0,3), (0,4)] 1 2 node831 node31
private theorem node833 : Cert [(0,3), (0,4), (7,10), (7,10)] 8 :=
  combine node832 (move 7 node79)
private theorem node834 : Cert [(0,3), (0,10), (7,10), (7,10)] 9 :=
  ask [(0,3), (0,10), (7,10), (7,10)] 1 4 node830 node833
private theorem node835 : Cert [(0,0), (0,3), (0,10), (7,10), (7,10)] 9 :=
  combine (point 1) node834
private theorem node836 : Cert [(0,3), (0,3), (0,10), (7,10), (7,10)] 11 :=
  ask [(0,3), (0,3), (0,10), (7,10), (7,10)] 0 0 (move 1 node829) node835
private theorem node837 : Cert [(0,1), (2,5), (2,5), (2,12), (9,12), (9,12)] 12 :=
  combine node4 (move 2 node836)
private theorem node838 : Cert [(0,1), (0,1), (0,5), (7,12), (9,12), (9,12)] 11 :=
  combine node441 (move 7 node103)
private theorem node839 : Cert [(0,1), (0,1), (0,5), (5,6)] 6 :=
  combine node441 (move 5 node4)
private theorem node840 : Cert [(0,1), (0,1), (2,4), (2,4)] 5 :=
  combine node6 (move 2 node31)
private theorem node841 : Cert [(0,1), (1,1), (1,1), (1,4)] 3 :=
  combine node4 (move 1 node561)
private theorem node842 : Cert [(0,0), (0,1), (0,4)] 4 :=
  combine (point 1) node574
private theorem node843 : Cert [(0,0), (0,0), (0,1), (0,4)] 4 :=
  combine (point 1) node842
private theorem node844 : Cert [(0,1), (0,1), (0,1), (0,4)] 5 :=
  ask [(0,1), (0,1), (0,1), (0,4)] 1 0 node841 node843
private theorem node845 : Cert [(0,1), (0,1), (0,4), (0,4)] 6 :=
  ask [(0,1), (0,1), (0,4), (0,4)] 2 1 node840 node844
private theorem node846 : Cert [(0,1), (0,1), (0,5), (0,6)] 7 :=
  ask [(0,1), (0,1), (0,5), (0,6)] 3 4 node839 node845
private theorem node847 : Cert [(0,1), (0,1), (0,5), (0,6), (9,12), (9,12)] 11 :=
  combine node846 (move 9 node79)
private theorem node848 : Cert [(0,1), (0,1), (0,5), (0,12), (9,12), (9,12)] 12 :=
  ask [(0,1), (0,1), (0,5), (0,12), (9,12), (9,12)] 3 6 node838 node847
private theorem node849 : Cert [(0,1), (0,5), (0,5), (0,12), (9,12), (9,12)] 13 :=
  ask [(0,1), (0,5), (0,5), (0,12), (9,12), (9,12)] 1 1 node837 node848
private theorem node850 : Cert [(0,1), (0,12), (0,12), (0,12), (9,12), (9,12)] 14 :=
  ask [(0,1), (0,12), (0,12), (0,12), (9,12), (9,12)] 2 5 node821 node849
private theorem node851 : Cert [(0,1), (0,12), (0,12), (0,12), (9,12), (9,12), (12,12)] 14 :=
  combine node850 (move 12 (point 1))
private theorem node852 : Cert [(0,1), (3,11), (3,11), (3,11), (10,11), (10,11), (10,11)] 11 :=
  combine node4 (move 3 node524)
private theorem node853 : Cert [(0,3), (2,3), (4,5), (4,5), (4,5)] 5 :=
  combine node46 (move 4 node11)
private theorem node854 : Cert [(0,5), (2,5), (4,5), (4,5), (4,5)] 7 :=
  ask [(0,5), (2,5), (4,5), (4,5), (4,5)] 1 3 node401 node853
private theorem node855 : Cert [(0,1), (0,2), (6,11), (8,11), (10,11), (10,11), (10,11)] 10 :=
  combine node66 (move 6 node854)
private theorem node856 : Cert [(0,1), (0,2), (4,5)] 4 :=
  combine node66 (move 4 node4)
private theorem node857 : Cert [(0,1), (0,2), (0,3)] 5 :=
  ask [(0,1), (0,2), (0,3)] 0 0 (move 1 node67) node209
private theorem node858 : Cert [(0,1), (0,2), (0,5)] 6 :=
  ask [(0,1), (0,2), (0,5)] 2 3 node856 node857
private theorem node859 : Cert [(0,1), (0,2), (0,5), (8,11), (10,11), (10,11), (10,11)] 10 :=
  combine node858 (move 8 node51)
private theorem node860 : Cert [(0,1), (0,2), (0,11), (8,11), (10,11), (10,11), (10,11)] 11 :=
  ask [(0,1), (0,2), (0,11), (8,11), (10,11), (10,11), (10,11)] 2 5 node855 node859
private theorem node861 : Cert [(0,1), (0,2), (4,6)] 5 :=
  combine node66 (move 4 node29)
private theorem node862 : Cert [(0,1), (0,2), (0,6)] 6 :=
  ask [(0,1), (0,2), (0,6)] 2 3 node861 node857
private theorem node863 : Cert [(0,1), (0,2), (0,6), (6,6)] 6 :=
  combine node862 (move 6 (point 1))
private theorem node864 : Cert [(0,1), (0,2), (0,7), (6,7)] 7 :=
  ask [(0,1), (0,2), (0,7), (6,7)] 3 6 node519 node863
private theorem node865 : Cert [(0,1), (0,2), (3,5), (3,5)] 6 :=
  combine node66 (move 3 node31)
private theorem node866 : Cert [(0,1), (0,2), (2,2), (2,5)] 5 :=
  combine node66 (move 2 node78)
private theorem node867 : Cert [(0,1), (0,2), (0,2), (0,5)] 6 :=
  ask [(0,1), (0,2), (0,2), (0,5)] 2 1 node866 node436
private theorem node868 : Cert [(0,1), (0,2), (0,5), (0,5)] 7 :=
  ask [(0,1), (0,2), (0,5), (0,5)] 2 2 node865 node867
private theorem node869 : Cert [(0,1), (0,2), (0,7), (0,7)] 8 :=
  ask [(0,1), (0,2), (0,7), (0,7)] 3 5 node864 node868
private theorem node870 : Cert [(0,1), (0,2), (0,7), (0,7), (10,11), (10,11), (10,11)] 10 :=
  combine node869 (move 10 node11)
private theorem node871 : Cert [(0,1), (0,2), (0,11), (0,11), (10,11), (10,11), (10,11)] 12 :=
  ask [(0,1), (0,2), (0,11), (0,11), (10,11), (10,11), (10,11)] 3 7 node860 node870
private theorem node872 : Cert [(0,1), (0,11), (0,11), (0,11), (10,11), (10,11), (10,11)] 13 :=
  ask [(0,1), (0,11), (0,11), (0,11), (10,11), (10,11), (10,11)] 1 2 node852 node871
private theorem node873 : Cert [(0,2), (0,2), (3,4)] 4 :=
  combine node31 (move 3 node4)
private theorem node874 : Cert [(0,4), (0,4), (3,4)] 5 :=
  ask [(0,4), (0,4), (3,4)] 1 2 node318 node873
private theorem node875 : Cert [(0,6), (0,6), (5,6)] 6 :=
  ask [(0,6), (0,6), (5,6)] 0 1 (move 2 node874) node490
private theorem node876 : Cert [(0,1), (3,9), (3,9), (8,9)] 7 :=
  combine node4 (move 3 node875)
private theorem node877 : Cert [(0,1), (0,2), (6,9)] 5 :=
  combine node66 (move 6 node43)
private theorem node878 : Cert [(0,1), (0,2), (0,9)] 7 :=
  ask [(0,1), (0,2), (0,9)] 2 5 node877 node858
private theorem node879 : Cert [(0,1), (0,2), (0,9), (9,9)] 7 :=
  combine node878 (move 9 (point 1))
private theorem node880 : Cert [(0,1), (0,2), (5,8)] 5 :=
  combine node66 (move 5 node43)
private theorem node881 : Cert [(0,1), (0,2), (0,8)] 6 :=
  ask [(0,1), (0,2), (0,8)] 2 4 node880 node271
private theorem node882 : Cert [(0,1), (0,2), (0,8), (8,8)] 6 :=
  combine node881 (move 8 (point 1))
private theorem node883 : Cert [(0,1), (0,2), (0,9), (8,9)] 8 :=
  ask [(0,1), (0,2), (0,9), (8,9)] 3 8 node879 node882
private theorem node884 : Cert [(0,1), (0,9), (0,9), (8,9)] 9 :=
  ask [(0,1), (0,9), (0,9), (8,9)] 1 2 node876 node883
private theorem node885 : Cert [(0,0), (0,7), (4,7), (4,7)] 7 :=
  combine (point 1) node451
private theorem node886 : Cert [(0,1), (0,7), (4,7), (4,7)] 8 :=
  ask [(0,1), (0,7), (4,7), (4,7)] 0 0 (move 1 node817) node885
private theorem node887 : Cert [(0,1), (0,3), (0,3)] 5 :=
  ask [(0,1), (0,3), (0,3)] 0 0 (move 1 node32) node80
private theorem node888 : Cert [(0,1), (0,3), (0,3), (5,7)] 7 :=
  combine node887 (move 5 node29)
private theorem node889 : Cert [(0,0), (0,2), (0,2), (0,3)] 5 :=
  combine (point 1) node210
private theorem node890 : Cert [(0,0), (0,3), (0,4)] 4 :=
  combine (point 1) node832
private theorem node891 : Cert [(0,3), (0,3), (0,4)] 6 :=
  ask [(0,3), (0,3), (0,4)] 0 0 (move 1 node210) node890
private theorem node892 : Cert [(0,0), (0,3), (0,3), (0,4)] 6 :=
  combine (point 1) node891
private theorem node893 : Cert [(0,1), (0,3), (0,3), (0,4)] 7 :=
  ask [(0,1), (0,3), (0,3), (0,4)] 0 0 (move 1 node889) node892
private theorem node894 : Cert [(0,1), (0,3), (0,3), (0,7)] 8 :=
  ask [(0,1), (0,3), (0,3), (0,7)] 3 4 node888 node893
private theorem node895 : Cert [(0,1), (0,7), (0,7), (0,7)] 9 :=
  ask [(0,1), (0,7), (0,7), (0,7)] 2 3 node886 node894
private theorem node896 : Cert [(0,1), (0,9), (0,9), (0,9)] 10 :=
  ask [(0,1), (0,9), (0,9), (0,9)] 3 7 node884 node895
private theorem node897 : Cert [(0,1), (0,9), (0,9), (0,9), (9,9), (9,11), (9,11)] 13 :=
  combine node896 (move 9 node32)
private theorem node898 : Cert [(0,1), (0,11), (0,11), (0,11), (9,11), (9,11), (9,11)] 14 :=
  ask [(0,1), (0,11), (0,11), (0,11), (9,11), (9,11), (9,11)] 4 9 node872 node897
private theorem node899 : Cert [(0,1), (0,12), (0,12), (0,12), (9,12), (9,12), (9,12)] 15 :=
  ask [(0,1), (0,12), (0,12), (0,12), (9,12), (9,12), (9,12)] 6 11 node851 node898
private theorem node900 : Cert [(0,12), (0,12), (0,12), (0,12), (9,12), (9,12), (9,12)] 16 :=
  ask [(0,12), (0,12), (0,12), (0,12), (9,12), (9,12), (9,12)] 0 1 (move 2 node795) node899
private theorem node901 : Cert [(0,1), (3,8), (3,8), (7,8)] 7 :=
  combine node4 (move 3 node151)
private theorem node902 : Cert [(0,1), (0,8), (0,8), (7,8)] 8 :=
  ask [(0,1), (0,8), (0,8), (7,8)] 1 2 node901 node516
private theorem node903 : Cert [(0,1), (2,6), (2,6), (2,6)] 7 :=
  combine node4 (move 2 node233)
private theorem node904 : Cert [(0,1), (0,1), (0,6), (0,6)] 7 :=
  ask [(0,1), (0,1), (0,6), (0,6)] 3 4 node669 node845
private theorem node905 : Cert [(0,1), (0,6), (0,6), (0,6)] 8 :=
  ask [(0,1), (0,6), (0,6), (0,6)] 1 1 node903 node904
private theorem node906 : Cert [(0,1), (0,8), (0,8), (0,8)] 9 :=
  ask [(0,1), (0,8), (0,8), (0,8)] 3 6 node902 node905
private theorem node907 : Cert [(0,8), (0,8), (0,8), (0,8)] 10 :=
  ask [(0,8), (0,8), (0,8), (0,8)] 0 1 (move 2 node498) node906
private theorem node908 : Cert [(0,8), (0,8), (0,8), (0,8), (8,8)] 10 :=
  combine node907 (move 8 (point 1))
private theorem node909 : Cert [(0,3), (0,3), (0,3), (4,5), (4,5)] 7 :=
  combine node81 (move 4 node6)
private theorem node910 : Cert [(0,5), (0,5), (0,5), (4,5), (4,5)] 8 :=
  ask [(0,5), (0,5), (0,5), (4,5), (4,5)] 2 3 node159 node909
private theorem node911 : Cert [(0,3), (1,3), (3,3)] 4 :=
  combine node125 (move 3 (point 1))
private theorem node912 : Cert [(0,3), (1,3), (3,3), (3,3)] 4 :=
  combine node911 (move 3 (point 1))
private theorem node913 : Cert [(0,2), (1,2), (2,2), (2,3)] 4 :=
  combine node22 (move 2 node4)
private theorem node914 : Cert [(0,3), (1,3), (2,3), (2,3)] 5 :=
  ask [(0,3), (1,3), (2,3), (2,3)] 2 2 node912 node913
private theorem node915 : Cert [(0,2), (4,6), (5,6), (5,6)] 5 :=
  combine node29 (move 4 node129)
private theorem node916 : Cert [(0,6), (4,6), (5,6), (5,6)] 6 :=
  ask [(0,6), (4,6), (5,6), (5,6)] 0 2 (move 3 node914) node915
private theorem node917 : Cert [(0,0), (0,6), (4,6), (5,6), (5,6)] 6 :=
  combine (point 1) node916
private theorem node918 : Cert [(0,6), (5,6), (6,6), (6,7)] 5 :=
  combine node351 (move 6 node4)
private theorem node919 : Cert [(0,7), (5,7), (6,7), (6,7)] 6 :=
  ask [(0,7), (5,7), (6,7), (6,7)] 2 6 node348 node918
private theorem node920 : Cert [(0,0), (0,7), (5,7), (6,7), (6,7)] 6 :=
  combine (point 1) node919
private theorem node921 : Cert [(0,1), (0,7), (5,7), (6,7), (6,7)] 7 :=
  ask [(0,1), (0,7), (5,7), (6,7), (6,7)] 0 0 (move 1 node917) node920
private theorem node922 : Cert [(0,1), (0,4), (0,4), (6,7), (6,7)] 7 :=
  combine node494 (move 6 node6)
private theorem node923 : Cert [(0,1), (0,7), (0,7), (6,7), (6,7)] 8 :=
  ask [(0,1), (0,7), (0,7), (6,7), (6,7)] 2 4 node921 node922
private theorem node924 : Cert [(0,7), (0,7), (0,7), (6,7), (6,7)] 9 :=
  ask [(0,7), (0,7), (0,7), (6,7), (6,7)] 0 1 (move 2 node910) node923
private theorem node925 : Cert [(0,5), (0,5), (0,5), (0,5), (6,7)] 9 :=
  combine node487 (move 6 node4)
private theorem node926 : Cert [(0,7), (0,7), (0,7), (0,7), (6,7)] 10 :=
  ask [(0,7), (0,7), (0,7), (0,7), (6,7)] 3 5 node924 node925
private theorem node927 : Cert [(0,8), (0,8), (0,8), (0,8), (6,8)] 11 :=
  ask [(0,8), (0,8), (0,8), (0,8), (6,8)] 4 7 node908 node926
private theorem node928 : Cert [(0,8), (0,8), (0,8), (0,8), (6,8), (9,12), (9,12)] 15 :=
  combine node927 (move 9 node79)
private theorem node929 : Cert [(0,8), (0,8), (0,8), (0,8), (6,8), (8,8)] 11 :=
  combine node927 (move 8 (point 1))
private theorem node930 : Cert [(0,8), (0,8), (0,8), (0,8), (6,8), (8,8), (8,12)] 14 :=
  combine node929 (move 8 node105)
private theorem node931 : Cert [(0,2), (4,7), (4,7), (6,7)] 7 :=
  combine node29 (move 4 node604)
private theorem node932 : Cert [(0,7), (4,7), (4,7), (6,7)] 8 :=
  ask [(0,7), (4,7), (4,7), (6,7)] 0 2 (move 3 node729) node931
private theorem node933 : Cert [(0,3), (0,3), (5,7)] 6 :=
  combine node79 (move 5 node29)
private theorem node934 : Cert [(0,3), (0,3), (0,7)] 7 :=
  ask [(0,3), (0,3), (0,7)] 2 4 node933 node891
private theorem node935 : Cert [(0,3), (0,3), (0,7), (7,7)] 7 :=
  combine node934 (move 7 (point 1))
private theorem node936 : Cert [(0,0), (0,2), (0,5)] 5 :=
  combine (point 1) node575
private theorem node937 : Cert [(0,2), (0,2), (0,5)] 6 :=
  ask [(0,2), (0,2), (0,5)] 0 0 (move 1 node493) node936
private theorem node938 : Cert [(0,3), (4,6)] 4 :=
  combine node43 (move 4 node29)
private theorem node939 : Cert [(0,3), (0,6)] 5 :=
  ask [(0,3), (0,6)] 1 3 node938 node79
private theorem node940 : Cert [(0,0), (0,3), (0,6)] 5 :=
  combine (point 1) node939
private theorem node941 : Cert [(0,3), (0,3), (0,6)] 7 :=
  ask [(0,3), (0,3), (0,6)] 0 0 (move 1 node937) node940
private theorem node942 : Cert [(0,3), (0,3), (0,6), (6,6)] 7 :=
  combine node941 (move 6 (point 1))
private theorem node943 : Cert [(0,3), (0,3), (0,7), (6,7)] 8 :=
  ask [(0,3), (0,3), (0,7), (6,7)] 3 6 node935 node942
private theorem node944 : Cert [(0,7), (0,7), (0,7), (6,7)] 9 :=
  ask [(0,7), (0,7), (0,7), (6,7)] 1 3 node932 node943
private theorem node945 : Cert [(0,7), (0,7), (0,7), (6,7), (7,7)] 9 :=
  combine node944 (move 7 (point 1))
private theorem node946 : Cert [(0,7), (0,7), (0,7), (6,7), (7,7), (7,7)] 9 :=
  combine node945 (move 7 (point 1))
private theorem node947 : Cert [(0,6), (0,6), (0,6), (6,6), (6,6)] 7 :=
  combine node525 (move 6 (point 1))
private theorem node948 : Cert [(0,6), (0,6), (0,6), (6,6), (6,6), (6,7)] 8 :=
  combine node947 (move 6 node4)
private theorem node949 : Cert [(0,7), (0,7), (0,7), (6,7), (6,7), (6,7)] 10 :=
  ask [(0,7), (0,7), (0,7), (6,7), (6,7), (6,7)] 4 6 node946 node948
private theorem node950 : Cert [(0,7), (0,7), (0,7), (6,7), (6,7), (6,7), (10,12)] 12 :=
  combine node949 (move 10 node29)
private theorem node951 : Cert [(0,7), (0,7), (0,7), (6,7), (7,7), (7,7), (7,9)] 11 :=
  combine node946 (move 7 node29)
private theorem node952 : Cert [(0,6), (0,6), (0,6), (6,6), (6,6), (6,7), (6,9)] 10 :=
  combine node947 (move 6 node557)
private theorem node953 : Cert [(0,7), (0,7), (0,7), (6,7), (6,7), (6,7), (6,9)] 12 :=
  ask [(0,7), (0,7), (0,7), (6,7), (6,7), (6,7), (6,9)] 4 6 node951 node952
private theorem node954 : Cert [(0,7), (0,7), (0,7), (6,7), (6,7), (6,7), (6,12)] 13 :=
  ask [(0,7), (0,7), (0,7), (6,7), (6,7), (6,7), (6,12)] 6 9 node950 node953
private theorem node955 : Cert [(0,5), (0,5), (0,5), (0,5), (6,7), (6,7), (6,12)] 13 :=
  combine node487 (move 6 node666)
private theorem node956 : Cert [(0,7), (0,7), (0,7), (0,7), (6,7), (6,7), (6,12)] 14 :=
  ask [(0,7), (0,7), (0,7), (0,7), (6,7), (6,7), (6,12)] 3 5 node954 node955
private theorem node957 : Cert [(0,8), (0,8), (0,8), (0,8), (6,8), (6,8), (6,12)] 15 :=
  ask [(0,8), (0,8), (0,8), (0,8), (6,8), (6,8), (6,12)] 5 7 node930 node956
private theorem node958 : Cert [(0,8), (0,8), (0,8), (0,8), (6,8), (6,12), (6,12)] 16 :=
  ask [(0,8), (0,8), (0,8), (0,8), (6,8), (6,12), (6,12)] 5 8 node928 node957
private theorem node959 : Cert [(0,12), (0,12), (0,12), (0,12), (6,12), (6,12), (6,12)] 17 :=
  ask [(0,12), (0,12), (0,12), (0,12), (6,12), (6,12), (6,12)] 4 8 node900 node958
private theorem node960 : Cert [(0,12), (0,12), (0,12), (0,12), (6,12), (6,12), (6,12), (12,12)] 17 :=
  combine node959 (move 12 (point 1))
private theorem node961 : Cert [(0,1), (0,1), (1,1), (1,1), (1,1)] 2 :=
  combine node6 (move 1 (point 3))
private theorem node962 : Cert [(0,0), (0,0), (0,0), (0,1), (0,1)] 2 :=
  combine (point 1) node26
private theorem node963 : Cert [(0,1), (0,1), (0,1), (0,1), (0,1)] 3 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,1)] 2 0 node961 node962
private theorem node964 : Cert [(0,0), (0,2), (0,2), (0,2), (1,2)] 4 :=
  combine (point 1) node602
private theorem node965 : Cert [(0,2), (0,2), (0,2), (0,2), (1,2)] 5 :=
  ask [(0,2), (0,2), (0,2), (0,2), (1,2)] 0 0 (move 1 node963) node964
private theorem node966 : Cert [(0,0), (0,3), (0,3), (0,3), (2,3)] 6 :=
  combine (point 1) node606
private theorem node967 : Cert [(0,3), (0,3), (0,3), (0,3), (2,3)] 7 :=
  ask [(0,3), (0,3), (0,3), (0,3), (2,3)] 0 0 (move 1 node965) node966
private theorem node968 : Cert [(0,0), (0,4), (0,4), (3,4)] 5 :=
  combine (point 1) node874
private theorem node969 : Cert [(0,4), (0,4), (0,4), (3,4)] 7 :=
  ask [(0,4), (0,4), (0,4), (3,4)] 0 0 (move 1 node606) node968
private theorem node970 : Cert [(0,0), (0,4), (0,4), (0,4), (3,4)] 7 :=
  combine (point 1) node969
private theorem node971 : Cert [(0,4), (0,4), (0,4), (0,4), (3,4)] 8 :=
  ask [(0,4), (0,4), (0,4), (0,4), (3,4)] 0 0 (move 1 node967) node970
private theorem node972 : Cert [(0,0), (0,5), (0,5), (4,5)] 6 :=
  combine (point 1) node151
private theorem node973 : Cert [(0,5), (0,5), (0,5), (4,5)] 8 :=
  ask [(0,5), (0,5), (0,5), (4,5)] 0 0 (move 1 node969) node972
private theorem node974 : Cert [(0,0), (0,5), (0,5), (0,5), (4,5)] 8 :=
  combine (point 1) node973
private theorem node975 : Cert [(0,5), (0,5), (0,5), (0,5), (4,5)] 9 :=
  ask [(0,5), (0,5), (0,5), (0,5), (4,5)] 0 0 (move 1 node971) node974
private theorem node976 : Cert [(0,5), (0,5), (0,5), (0,5), (4,5), (5,5)] 9 :=
  combine node975 (move 5 (point 1))
private theorem node977 : Cert [(0,5), (0,5), (0,5), (0,5), (4,5), (5,5), (5,5)] 9 :=
  combine node976 (move 5 (point 1))
private theorem node978 : Cert [(0,5), (0,5), (0,5), (0,5), (4,5), (5,5), (5,5), (5,5)] 9 :=
  combine node977 (move 5 (point 1))
private theorem node979 : Cert [(0,4), (0,4), (0,4), (0,4), (4,4)] 7 :=
  combine node483 (move 4 (point 1))
private theorem node980 : Cert [(0,4), (0,4), (0,4), (0,4), (4,4), (4,4)] 7 :=
  combine node979 (move 4 (point 1))
private theorem node981 : Cert [(0,4), (0,4), (0,4), (0,4), (4,4), (4,4), (4,5), (4,5)] 9 :=
  combine node980 (move 4 node6)
private theorem node982 : Cert [(0,5), (0,5), (0,5), (0,5), (4,5), (4,5), (4,5), (4,5)] 10 :=
  ask [(0,5), (0,5), (0,5), (0,5), (4,5), (4,5), (4,5), (4,5)] 5 4 node978 node981
private theorem node983 : Cert [(0,3), (0,3), (0,3), (4,5), (4,5), (4,5), (4,5)] 8 :=
  combine node81 (move 4 node76)
private theorem node984 : Cert [(0,5), (0,5), (0,5), (4,5), (4,5), (4,5), (4,5)] 9 :=
  ask [(0,5), (0,5), (0,5), (4,5), (4,5), (4,5), (4,5)] 2 3 node547 node983
private theorem node985 : Cert [(0,1), (2,7), (2,7), (2,7), (6,7), (6,7), (6,7), (6,7)] 10 :=
  combine node4 (move 2 node984)
private theorem node986 : Cert [(0,7), (2,7), (2,7), (2,7), (6,7), (6,7), (6,7), (6,7)] 11 :=
  ask [(0,7), (2,7), (2,7), (2,7), (6,7), (6,7), (6,7), (6,7)] 0 1 (move 2 node982) node985
private theorem node987 : Cert [(0,3), (6,11), (6,11), (6,11), (10,11), (10,11), (10,11), (10,11)] 11 :=
  combine node43 (move 6 node984)
private theorem node988 : Cert [(0,11), (6,11), (6,11), (6,11), (10,11), (10,11), (10,11), (10,11)] 12 :=
  ask [(0,11), (6,11), (6,11), (6,11), (10,11), (10,11), (10,11), (10,11)] 0 3 (move 4 node986) node987
private theorem node989 : Cert [(0,2), (4,6), (5,6)] 5 :=
  combine node29 (move 4 node21)
private theorem node990 : Cert [(0,6), (4,6), (5,6)] 6 :=
  ask [(0,6), (4,6), (5,6)] 0 2 (move 3 node648) node989
private theorem node991 : Cert [(0,6), (4,6), (5,6), (6,6)] 6 :=
  combine node990 (move 6 (point 1))
private theorem node992 : Cert [(0,6), (4,6), (5,6), (6,6), (6,6)] 6 :=
  combine node991 (move 6 (point 1))
private theorem node993 : Cert [(0,6), (4,6), (5,6), (6,6), (6,6), (6,6)] 6 :=
  combine node992 (move 6 (point 1))
private theorem node994 : Cert [(0,6), (4,6), (5,6), (5,6), (5,6), (5,6)] 7 :=
  ask [(0,6), (4,6), (5,6), (5,6), (5,6), (5,6)] 3 5 node993 node757
private theorem node995 : Cert [(0,5), (5,5), (5,11), (9,11), (10,11), (10,11), (10,11), (10,11)] 10 :=
  combine node137 (move 5 node994)
private theorem node996 : Cert [(0,2), (5,7), (6,7)] 5 :=
  combine node29 (move 5 node21)
private theorem node997 : Cert [(0,7), (5,7), (6,7)] 6 :=
  ask [(0,7), (5,7), (6,7)] 0 2 (move 3 node673) node996
private theorem node998 : Cert [(0,7), (5,7), (6,7), (7,7)] 6 :=
  combine node997 (move 7 (point 1))
private theorem node999 : Cert [(0,7), (5,7), (6,7), (7,7), (7,7)] 6 :=
  combine node998 (move 7 (point 1))
private theorem node1000 : Cert [(0,7), (5,7), (6,7), (7,7), (7,7), (7,7)] 6 :=
  combine node999 (move 7 (point 1))
private theorem node1001 : Cert [(0,6), (5,6), (6,6), (6,6), (6,7), (6,7)] 6 :=
  combine node391 (move 6 node6)
private theorem node1002 : Cert [(0,7), (5,7), (6,7), (6,7), (6,7), (6,7)] 7 :=
  ask [(0,7), (5,7), (6,7), (6,7), (6,7), (6,7)] 3 6 node1000 node1001
private theorem node1003 : Cert [(0,4), (4,4), (4,11), (9,11), (10,11), (10,11), (10,11), (10,11)] 10 :=
  combine node106 (move 4 node1002)
private theorem node1004 : Cert [(0,5), (4,5), (4,11), (9,11), (10,11), (10,11), (10,11), (10,11)] 11 :=
  ask [(0,5), (4,5), (4,11), (9,11), (10,11), (10,11), (10,11), (10,11)] 1 4 node995 node1003
private theorem node1005 : Cert [(0,5), (4,5), (4,8), (4,8), (10,11), (10,11), (10,11), (10,11)] 11 :=
  combine node290 (move 10 node76)
private theorem node1006 : Cert [(0,5), (4,5), (4,11), (4,11), (10,11), (10,11), (10,11), (10,11)] 12 :=
  ask [(0,5), (4,5), (4,11), (4,11), (10,11), (10,11), (10,11), (10,11)] 3 8 node1004 node1005
private theorem node1007 : Cert [(0,11), (4,11), (4,11), (4,11), (10,11), (10,11), (10,11), (10,11)] 13 :=
  ask [(0,11), (4,11), (4,11), (4,11), (10,11), (10,11), (10,11), (10,11)] 1 5 node988 node1006
private theorem node1008 : Cert [(0,0), (0,4), (0,4), (0,4), (1,4)] 7 :=
  combine (point 1) node202
private theorem node1009 : Cert [(0,4), (0,4), (0,4), (0,4), (1,4)] 8 :=
  ask [(0,4), (0,4), (0,4), (0,4), (1,4)] 0 0 (move 1 node91) node1008
private theorem node1010 : Cert [(0,0), (0,5), (0,5), (0,5), (2,5)] 8 :=
  combine (point 1) node364
private theorem node1011 : Cert [(0,5), (0,5), (0,5), (0,5), (2,5)] 9 :=
  ask [(0,5), (0,5), (0,5), (0,5), (2,5)] 0 0 (move 1 node1009) node1010
private theorem node1012 : Cert [(0,0), (1,6), (1,6), (1,6), (3,6)] 8 :=
  combine (point 1) (move 1 node364)
private theorem node1013 : Cert [(0,6), (1,6), (1,6), (1,6), (3,6)] 10 :=
  ask [(0,6), (1,6), (1,6), (1,6), (3,6)] 0 0 (move 1 node1011) node1012
private theorem node1014 : Cert [(0,2), (4,9), (4,9), (4,9), (6,9)] 10 :=
  combine node29 (move 4 node364)
private theorem node1015 : Cert [(0,9), (4,9), (4,9), (4,9), (6,9)] 11 :=
  ask [(0,9), (4,9), (4,9), (4,9), (6,9)] 0 2 (move 3 node1013) node1014
private theorem node1016 : Cert [(0,9), (4,9), (4,9), (4,9), (6,9), (10,11), (10,11), (10,11)] 13 :=
  combine node1015 (move 10 node11)
private theorem node1017 : Cert [(0,11), (4,11), (4,11), (4,11), (6,11), (10,11), (10,11), (10,11)] 14 :=
  ask [(0,11), (4,11), (4,11), (4,11), (6,11), (10,11), (10,11), (10,11)] 4 9 node1007 node1016
private theorem node1018 : Cert [(0,3), (1,3), (4,5)] 5 :=
  combine node125 (move 4 node4)
private theorem node1019 : Cert [(0,5), (1,5), (4,5)] 6 :=
  ask [(0,5), (1,5), (4,5)] 1 3 node131 node1018
private theorem node1020 : Cert [(0,5), (1,5), (4,5), (5,5)] 6 :=
  combine node1019 (move 5 (point 1))
private theorem node1021 : Cert [(0,5), (1,5), (4,5), (5,5), (5,5)] 6 :=
  combine node1020 (move 5 (point 1))
private theorem node1022 : Cert [(0,5), (1,5), (4,5), (5,5), (5,5), (5,5)] 6 :=
  combine node1021 (move 5 (point 1))
private theorem node1023 : Cert [(0,4), (1,4), (4,4)] 4 :=
  combine node198 (move 4 (point 1))
private theorem node1024 : Cert [(0,4), (1,4), (4,4), (4,4)] 4 :=
  combine node1023 (move 4 (point 1))
private theorem node1025 : Cert [(0,4), (1,4), (4,4), (4,4), (4,5), (4,5)] 6 :=
  combine node1024 (move 4 node6)
private theorem node1026 : Cert [(0,5), (1,5), (4,5), (4,5), (4,5), (4,5)] 7 :=
  ask [(0,5), (1,5), (4,5), (4,5), (4,5), (4,5)] 3 4 node1022 node1025
private theorem node1027 : Cert [(0,3), (0,3), (6,11), (7,11), (10,11), (10,11), (10,11), (10,11)] 11 :=
  combine node79 (move 6 node1026)
private theorem node1028 : Cert [(0,3), (0,3), (0,5), (7,11), (10,11), (10,11), (10,11), (10,11)] 11 :=
  combine node427 (move 7 node706)
private theorem node1029 : Cert [(0,3), (0,3), (0,11), (7,11), (10,11), (10,11), (10,11), (10,11)] 12 :=
  ask [(0,3), (0,3), (0,11), (7,11), (10,11), (10,11), (10,11), (10,11)] 2 5 node1027 node1028
private theorem node1030 : Cert [(0,3), (0,3), (6,9), (7,9)] 8 :=
  combine node79 (move 6 node125)
private theorem node1031 : Cert [(0,3), (0,3), (0,5), (7,9)] 8 :=
  combine node427 (move 7 node29)
private theorem node1032 : Cert [(0,3), (0,3), (0,9), (7,9)] 9 :=
  ask [(0,3), (0,3), (0,9), (7,9)] 2 5 node1030 node1031
private theorem node1033 : Cert [(0,3), (0,3), (0,9), (7,9), (9,9)] 9 :=
  combine node1032 (move 9 (point 1))
private theorem node1034 : Cert [(0,3), (0,3), (5,8), (7,8), (7,8)] 8 :=
  combine node79 (move 5 node173)
private theorem node1035 : Cert [(0,3), (0,3), (0,4), (7,8), (7,8)] 8 :=
  combine node891 (move 7 node6)
private theorem node1036 : Cert [(0,3), (0,3), (0,8), (7,8), (7,8)] 9 :=
  ask [(0,3), (0,3), (0,8), (7,8), (7,8)] 2 4 node1034 node1035
private theorem node1037 : Cert [(0,3), (0,3), (0,9), (7,9), (7,9)] 10 :=
  ask [(0,3), (0,3), (0,9), (7,9), (7,9)] 4 8 node1033 node1036
private theorem node1038 : Cert [(0,3), (0,3), (0,9), (7,9), (7,9), (10,11), (10,11), (10,11)] 12 :=
  combine node1037 (move 10 node11)
private theorem node1039 : Cert [(0,3), (0,3), (0,11), (7,11), (7,11), (10,11), (10,11), (10,11)] 13 :=
  ask [(0,3), (0,3), (0,11), (7,11), (7,11), (10,11), (10,11), (10,11)] 4 9 node1029 node1038
private theorem node1040 : Cert [(0,3), (0,3), (0,6), (0,6), (6,11), (10,11), (10,11), (10,11)] 13 :=
  combine node447 (move 6 node143)
private theorem node1041 : Cert [(0,3), (0,3), (0,11), (0,11), (6,11), (10,11), (10,11), (10,11)] 14 :=
  ask [(0,3), (0,3), (0,11), (0,11), (6,11), (10,11), (10,11), (10,11)] 3 6 node1039 node1040
private theorem node1042 : Cert [(0,11), (0,11), (0,11), (0,11), (6,11), (10,11), (10,11), (10,11)] 15 :=
  ask [(0,11), (0,11), (0,11), (0,11), (6,11), (10,11), (10,11), (10,11)] 1 3 node1017 node1041
private theorem node1043 : Cert [(0,9), (0,9), (0,9), (0,9), (6,9), (9,9), (9,11), (9,11)] 15 :=
  combine node501 (move 9 node31)
private theorem node1044 : Cert [(0,11), (0,11), (0,11), (0,11), (6,11), (9,11), (9,11), (9,11)] 16 :=
  ask [(0,11), (0,11), (0,11), (0,11), (6,11), (9,11), (9,11), (9,11)] 5 9 node1042 node1043
private theorem node1045 : Cert [(0,8), (0,8), (0,8), (0,8), (6,8), (6,8), (9,11), (9,11)] 15 :=
  combine node529 (move 9 node31)
private theorem node1046 : Cert [(0,1), (3,6), (3,6), (5,6)] 6 :=
  combine node4 (move 3 node604)
private theorem node1047 : Cert [(0,6), (3,6), (3,6), (5,6)] 8 :=
  ask [(0,6), (3,6), (3,6), (5,6)] 0 1 (move 2 node729) node1046
private theorem node1048 : Cert [(0,6), (3,6), (3,6), (5,6), (6,6)] 8 :=
  combine node1047 (move 6 (point 1))
private theorem node1049 : Cert [(0,6), (3,6), (3,6), (5,6), (6,6), (6,6)] 8 :=
  combine node1048 (move 6 (point 1))
private theorem node1050 : Cert [(0,6), (3,6), (3,6), (5,6), (6,6), (6,6), (6,6)] 8 :=
  combine node1049 (move 6 (point 1))
private theorem node1051 : Cert [(0,5), (3,5), (3,5), (5,5)] 6 :=
  combine node591 (move 5 (point 1))
private theorem node1052 : Cert [(0,5), (3,5), (3,5), (5,5), (5,5)] 6 :=
  combine node1051 (move 5 (point 1))
private theorem node1053 : Cert [(0,5), (3,5), (3,5), (5,5), (5,5), (5,6), (5,6)] 8 :=
  combine node1052 (move 5 node6)
private theorem node1054 : Cert [(0,6), (3,6), (3,6), (5,6), (5,6), (5,6), (5,6)] 9 :=
  ask [(0,6), (3,6), (3,6), (5,6), (5,6), (5,6), (5,6)] 4 5 node1050 node1053
private theorem node1055 : Cert [(0,1), (0,1), (3,5), (4,5), (4,5), (4,5), (4,5)] 6 :=
  combine node6 (move 3 node28)
private theorem node1056 : Cert [(0,1), (0,1), (0,2), (4,5), (4,5), (4,5), (4,5)] 6 :=
  combine node60 (move 4 node76)
private theorem node1057 : Cert [(0,1), (0,1), (0,5), (4,5), (4,5), (4,5), (4,5)] 7 :=
  ask [(0,1), (0,1), (0,5), (4,5), (4,5), (4,5), (4,5)] 2 2 node1055 node1056
private theorem node1058 : Cert [(0,2), (0,6), (5,6)] 6 :=
  ask [(0,2), (0,6), (5,6)] 2 5 node679 node576
private theorem node1059 : Cert [(0,2), (0,6), (5,6), (6,6)] 6 :=
  combine node1058 (move 6 (point 1))
private theorem node1060 : Cert [(0,2), (0,6), (5,6), (6,6), (6,6)] 6 :=
  combine node1059 (move 6 (point 1))
private theorem node1061 : Cert [(0,2), (0,6), (5,6), (6,6), (6,6), (6,6)] 6 :=
  combine node1060 (move 6 (point 1))
private theorem node1062 : Cert [(0,2), (0,5), (5,5), (5,5)] 5 :=
  combine node576 (move 5 (point 1))
private theorem node1063 : Cert [(0,2), (0,5), (5,5), (5,5), (5,6), (5,6)] 7 :=
  combine node1062 (move 5 node6)
private theorem node1064 : Cert [(0,2), (0,6), (5,6), (5,6), (5,6), (5,6)] 8 :=
  ask [(0,2), (0,6), (5,6), (5,6), (5,6), (5,6)] 3 5 node1061 node1063
private theorem node1065 : Cert [(0,0), (0,2), (0,6), (5,6), (5,6), (5,6), (5,6)] 8 :=
  combine (point 1) node1064
private theorem node1066 : Cert [(0,2), (0,2), (0,6), (5,6), (5,6), (5,6), (5,6)] 9 :=
  ask [(0,2), (0,2), (0,6), (5,6), (5,6), (5,6), (5,6)] 0 0 (move 1 node1057) node1065
private theorem node1067 : Cert [(0,6), (0,6), (0,6), (5,6), (5,6), (5,6), (5,6)] 10 :=
  ask [(0,6), (0,6), (0,6), (5,6), (5,6), (5,6), (5,6)] 1 2 node1054 node1066
private theorem node1068 : Cert [(0,4), (0,4), (0,4), (4,4)] 6 :=
  combine node233 (move 4 (point 1))
private theorem node1069 : Cert [(0,4), (0,4), (0,4), (4,4), (4,6), (4,6), (4,6)] 10 :=
  combine node1068 (move 4 node33)
private theorem node1070 : Cert [(0,6), (0,6), (0,6), (4,6), (4,6), (4,6), (4,6)] 11 :=
  ask [(0,6), (0,6), (0,6), (4,6), (4,6), (4,6), (4,6)] 3 4 node1067 node1069
private theorem node1071 : Cert [(0,1), (4,8), (5,8), (7,8), (7,8), (7,8), (7,8)] 8 :=
  combine node4 (move 4 node326)
private theorem node1072 : Cert [(0,1), (0,3), (5,8), (7,8), (7,8), (7,8), (7,8)] 8 :=
  combine node557 (move 5 node370)
private theorem node1073 : Cert [(0,1), (0,8), (5,8), (7,8), (7,8), (7,8), (7,8)] 9 :=
  ask [(0,1), (0,8), (5,8), (7,8), (7,8), (7,8), (7,8)] 1 3 node1071 node1072
private theorem node1074 : Cert [(0,1), (0,6), (5,6), (6,6), (6,8), (6,8), (6,8)] 9 :=
  combine node490 (move 6 node34)
private theorem node1075 : Cert [(0,1), (0,8), (5,8), (6,8), (6,8), (6,8), (6,8)] 10 :=
  ask [(0,1), (0,8), (5,8), (6,8), (6,8), (6,8), (6,8)] 3 6 node1073 node1074
private theorem node1076 : Cert [(0,1), (0,4), (0,4), (6,8), (6,8), (6,8), (6,8)] 10 :=
  combine node494 (move 6 node77)
private theorem node1077 : Cert [(0,1), (0,8), (0,8), (6,8), (6,8), (6,8), (6,8)] 11 :=
  ask [(0,1), (0,8), (0,8), (6,8), (6,8), (6,8), (6,8)] 2 4 node1075 node1076
private theorem node1078 : Cert [(0,8), (0,8), (0,8), (6,8), (6,8), (6,8), (6,8)] 12 :=
  ask [(0,8), (0,8), (0,8), (6,8), (6,8), (6,8), (6,8)] 0 1 (move 2 node1070) node1077
private theorem node1079 : Cert [(0,8), (0,8), (0,8), (6,8), (6,8), (6,8), (6,8), (10,11)] 13 :=
  combine node1078 (move 10 node4)
private theorem node1080 : Cert [(0,4), (4,4), (4,6), (5,6)] 6 :=
  combine node106 (move 4 node21)
private theorem node1081 : Cert [(0,6), (4,6), (4,6), (5,6)] 7 :=
  ask [(0,6), (4,6), (4,6), (5,6)] 1 4 node394 node1080
private theorem node1082 : Cert [(0,6), (4,6), (4,6), (5,6), (6,6)] 7 :=
  combine node1081 (move 6 (point 1))
private theorem node1083 : Cert [(0,6), (4,6), (4,6), (5,6), (6,6), (6,6)] 7 :=
  combine node1082 (move 6 (point 1))
private theorem node1084 : Cert [(0,6), (4,6), (4,6), (5,6), (6,6), (6,6), (6,6)] 7 :=
  combine node1083 (move 6 (point 1))
private theorem node1085 : Cert [(0,6), (4,6), (4,6), (5,6), (6,6), (6,6), (6,6), (6,7)] 8 :=
  combine node1084 (move 6 node4)
private theorem node1086 : Cert [(0,5), (4,5), (4,5), (5,5), (5,5), (5,6), (5,6), (5,7)] 8 :=
  combine node404 (move 5 node60)
private theorem node1087 : Cert [(0,6), (4,6), (4,6), (5,6), (5,6), (5,6), (5,6), (5,7)] 9 :=
  ask [(0,6), (4,6), (4,6), (5,6), (5,6), (5,6), (5,6), (5,7)] 4 5 node1085 node1086
private theorem node1088 : Cert [(0,3), (0,3), (4,6), (5,6), (5,6), (5,6), (5,6), (5,7)] 9 :=
  combine node79 (move 4 node72)
private theorem node1089 : Cert [(0,6), (0,6), (4,6), (5,6), (5,6), (5,6), (5,6), (5,7)] 10 :=
  ask [(0,6), (0,6), (4,6), (5,6), (5,6), (5,6), (5,6), (5,7)] 1 3 node1087 node1088
private theorem node1090 : Cert [(0,2), (0,2), (0,2), (0,3)] 5 :=
  ask [(0,2), (0,2), (0,2), (0,3)] 2 1 node536 node560
private theorem node1091 : Cert [(0,4), (0,4), (4,4), (4,4), (4,6), (4,6), (4,6), (4,7)] 10 :=
  combine node157 (move 4 node1090)
private theorem node1092 : Cert [(0,6), (0,6), (4,6), (4,6), (4,6), (4,6), (4,6), (4,7)] 11 :=
  ask [(0,6), (0,6), (4,6), (4,6), (4,6), (4,6), (4,6), (4,7)] 3 4 node1089 node1091
private theorem node1093 : Cert [(0,0), (0,0), (0,2), (0,2), (0,3)] 5 :=
  combine (point 1) node889
private theorem node1094 : Cert [(0,2), (0,2), (0,2), (0,2), (0,3)] 6 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,3)] 1 0 node335 node1093
private theorem node1095 : Cert [(0,3), (0,3), (0,3), (4,6), (4,6), (4,6), (4,6), (4,7)] 11 :=
  combine node81 (move 4 node1094)
private theorem node1096 : Cert [(0,6), (0,6), (0,6), (4,6), (4,6), (4,6), (4,6), (4,7)] 12 :=
  ask [(0,6), (0,6), (0,6), (4,6), (4,6), (4,6), (4,6), (4,7)] 2 3 node1092 node1095
private theorem node1097 : Cert [(0,4), (3,4), (3,4), (4,4), (4,4), (4,4), (4,5)] 5 :=
  combine node321 (move 4 node4)
private theorem node1098 : Cert [(0,3), (3,3), (3,3), (3,3), (3,4), (3,4), (3,5)] 5 :=
  combine node322 (move 3 node60)
private theorem node1099 : Cert [(0,4), (3,4), (3,4), (3,4), (3,4), (3,4), (3,5)] 6 :=
  ask [(0,4), (3,4), (3,4), (3,4), (3,4), (3,4), (3,5)] 3 3 node1097 node1098
private theorem node1100 : Cert [(0,2), (1,2), (3,4), (3,4), (3,4), (3,4), (3,5)] 7 :=
  combine node21 (move 3 node70)
private theorem node1101 : Cert [(0,4), (1,4), (3,4), (3,4), (3,4), (3,4), (3,5)] 8 :=
  ask [(0,4), (1,4), (3,4), (3,4), (3,4), (3,4), (3,5)] 1 2 node1099 node1100
private theorem node1102 : Cert [(0,2), (1,2), (2,2), (2,4), (2,4), (2,4), (2,5)] 8 :=
  combine node22 (move 2 node1090)
private theorem node1103 : Cert [(0,4), (1,4), (2,4), (2,4), (2,4), (2,4), (2,5)] 9 :=
  ask [(0,4), (1,4), (2,4), (2,4), (2,4), (2,4), (2,5)] 2 2 node1101 node1102
private theorem node1104 : Cert [(0,0), (0,2), (0,2), (0,2), (0,3)] 5 :=
  combine (point 1) node1090
private theorem node1105 : Cert [(0,0), (0,0), (0,2), (0,2), (0,2), (0,3)] 5 :=
  combine (point 1) node1104
private theorem node1106 : Cert [(0,2), (0,2), (0,2), (0,2), (0,2), (0,3)] 6 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,2), (0,3)] 1 0 node72 node1105
private theorem node1107 : Cert [(0,0), (1,3), (1,3), (1,3), (1,3), (1,4)] 6 :=
  combine (point 1) (move 1 node1094)
private theorem node1108 : Cert [(0,3), (1,3), (1,3), (1,3), (1,3), (1,4)] 7 :=
  ask [(0,3), (1,3), (1,3), (1,3), (1,3), (1,4)] 0 0 (move 1 node1106) node1107
private theorem node1109 : Cert [(0,2), (4,7), (5,7), (5,7), (5,7), (5,7), (5,8)] 9 :=
  combine node29 (move 4 node1108)
private theorem node1110 : Cert [(0,7), (4,7), (5,7), (5,7), (5,7), (5,7), (5,8)] 10 :=
  ask [(0,7), (4,7), (5,7), (5,7), (5,7), (5,7), (5,8)] 0 2 (move 3 node1103) node1109
private theorem node1111 : Cert [(0,0), (0,7), (4,7), (5,7), (5,7), (5,7), (5,7), (5,8)] 10 :=
  combine (point 1) node1110
private theorem node1112 : Cert [(0,2), (0,2), (1,2), (2,2), (2,2), (2,2), (2,3)] 5 :=
  combine node458 (move 2 node56)
private theorem node1113 : Cert [(0,1), (0,1), (1,1), (1,1), (1,2), (1,2), (1,3)] 5 :=
  combine node6 (move 1 node62)
private theorem node1114 : Cert [(0,2), (0,2), (1,2), (1,2), (1,2), (1,2), (1,3)] 6 :=
  ask [(0,2), (0,2), (1,2), (1,2), (1,2), (1,2), (1,3)] 3 1 node1112 node1113
private theorem node1115 : Cert [(0,3), (2,3), (2,3), (2,3), (2,3), (4,4)] 5 :=
  combine node370 (move 4 (point 1))
private theorem node1116 : Cert [(0,3), (2,3), (2,3), (3,3)] 4 :=
  combine node173 (move 3 (point 1))
private theorem node1117 : Cert [(0,3), (2,3), (2,3), (3,3), (3,3)] 4 :=
  combine node1116 (move 3 (point 1))
private theorem node1118 : Cert [(0,3), (2,3), (2,3), (3,3), (3,3), (3,3)] 4 :=
  combine node1117 (move 3 (point 1))
private theorem node1119 : Cert [(0,2), (2,2), (2,2), (2,2)] 2 :=
  combine node49 (move 2 (point 1))
private theorem node1120 : Cert [(0,2), (2,2), (2,2), (2,2), (2,3), (2,3)] 4 :=
  combine node1119 (move 2 node6)
private theorem node1121 : Cert [(0,3), (2,3), (2,3), (2,3), (2,3), (2,3)] 5 :=
  ask [(0,3), (2,3), (2,3), (2,3), (2,3), (2,3)] 3 2 node1118 node1120
private theorem node1122 : Cert [(0,3), (2,3), (2,3), (2,3), (2,3), (2,4)] 6 :=
  ask [(0,3), (2,3), (2,3), (2,3), (2,3), (2,4)] 5 3 node1115 node1121
private theorem node1123 : Cert [(0,0), (0,3), (2,3), (2,3), (2,3), (2,3), (2,4)] 6 :=
  combine (point 1) node1122
private theorem node1124 : Cert [(0,3), (0,3), (2,3), (2,3), (2,3), (2,3), (2,4)] 7 :=
  ask [(0,3), (0,3), (2,3), (2,3), (2,3), (2,3), (2,4)] 0 0 (move 1 node1114) node1123
private theorem node1125 : Cert [(0,1), (0,1), (1,1), (1,3), (1,3), (1,3), (1,4)] 7 :=
  combine node6 (move 1 node1104)
private theorem node1126 : Cert [(0,3), (0,3), (1,3), (1,3), (1,3), (1,3), (1,4)] 8 :=
  ask [(0,3), (0,3), (1,3), (1,3), (1,3), (1,3), (1,4)] 2 1 node1124 node1125
private theorem node1127 : Cert [(0,1), (2,5), (3,5), (3,5), (3,5), (3,5), (3,6)] 8 :=
  combine node4 (move 2 node1108)
private theorem node1128 : Cert [(0,5), (2,5), (3,5), (3,5), (3,5), (3,5), (3,6)] 9 :=
  ask [(0,5), (2,5), (3,5), (3,5), (3,5), (3,5), (3,6)] 0 1 (move 2 node1126) node1127
private theorem node1129 : Cert [(0,2), (5,8), (6,8), (6,8), (6,8), (6,8), (6,9)] 9 :=
  combine node29 (move 5 node1108)
private theorem node1130 : Cert [(0,8), (5,8), (6,8), (6,8), (6,8), (6,8), (6,9)] 10 :=
  ask [(0,8), (5,8), (6,8), (6,8), (6,8), (6,8), (6,9)] 0 2 (move 3 node1128) node1129
private theorem node1131 : Cert [(0,0), (0,8), (5,8), (6,8), (6,8), (6,8), (6,8), (6,9)] 10 :=
  combine (point 1) node1130
private theorem node1132 : Cert [(0,1), (0,8), (5,8), (6,8), (6,8), (6,8), (6,8), (6,9)] 11 :=
  ask [(0,1), (0,8), (5,8), (6,8), (6,8), (6,8), (6,8), (6,9)] 0 0 (move 1 node1111) node1131
private theorem node1133 : Cert [(0,1), (0,4), (0,4), (6,8), (6,8), (6,8), (6,8), (6,9)] 11 :=
  combine node494 (move 6 node1094)
private theorem node1134 : Cert [(0,1), (0,8), (0,8), (6,8), (6,8), (6,8), (6,8), (6,9)] 12 :=
  ask [(0,1), (0,8), (0,8), (6,8), (6,8), (6,8), (6,8), (6,9)] 2 4 node1132 node1133
private theorem node1135 : Cert [(0,8), (0,8), (0,8), (6,8), (6,8), (6,8), (6,8), (6,9)] 13 :=
  ask [(0,8), (0,8), (0,8), (6,8), (6,8), (6,8), (6,8), (6,9)] 0 1 (move 2 node1096) node1134
private theorem node1136 : Cert [(0,8), (0,8), (0,8), (6,8), (6,8), (6,8), (6,8), (6,11)] 14 :=
  ask [(0,8), (0,8), (0,8), (6,8), (6,8), (6,8), (6,8), (6,11)] 7 9 node1079 node1135
private theorem node1137 : Cert [(0,5), (0,5), (0,5), (0,5), (6,8), (6,8), (6,8), (6,11)] 14 :=
  combine node487 (move 6 node437)
private theorem node1138 : Cert [(0,8), (0,8), (0,8), (0,8), (6,8), (6,8), (6,8), (6,11)] 15 :=
  ask [(0,8), (0,8), (0,8), (0,8), (6,8), (6,8), (6,8), (6,11)] 3 5 node1136 node1137
private theorem node1139 : Cert [(0,8), (0,8), (0,8), (0,8), (6,8), (6,8), (6,11), (6,11)] 16 :=
  ask [(0,8), (0,8), (0,8), (0,8), (6,8), (6,8), (6,11), (6,11)] 6 8 node1045 node1138
private theorem node1140 : Cert [(0,11), (0,11), (0,11), (0,11), (6,11), (6,11), (6,11), (6,11)] 17 :=
  ask [(0,11), (0,11), (0,11), (0,11), (6,11), (6,11), (6,11), (6,11)] 5 8 node1044 node1139
private theorem node1141 : Cert [(0,12), (0,12), (0,12), (0,12), (6,12), (6,12), (6,12), (6,12)] 18 :=
  ask [(0,12), (0,12), (0,12), (0,12), (6,12), (6,12), (6,12), (6,12)] 7 11 node960 node1140
private theorem node1142 : Cert [(0,12), (0,12), (0,12), (0,12), (6,12), (6,12), (6,12), (6,12), (12,12)] 18 :=
  combine node1141 (move 12 (point 1))
private theorem node1143 : Cert [(0,11), (0,11), (0,11), (0,11), (6,11), (6,11), (6,11), (6,11), (11,11)] 17 :=
  combine node1140 (move 11 (point 1))
private theorem node1144 : Cert [(0,4), (1,4), (1,4), (4,4)] 6 :=
  combine node449 (move 4 (point 1))
private theorem node1145 : Cert [(0,4), (1,4), (1,4), (4,4), (4,4)] 6 :=
  combine node1144 (move 4 (point 1))
private theorem node1146 : Cert [(0,3), (1,3), (1,3), (3,3), (3,4)] 6 :=
  combine node331 (move 3 node4)
private theorem node1147 : Cert [(0,4), (1,4), (1,4), (3,4), (3,4)] 7 :=
  ask [(0,4), (1,4), (1,4), (3,4), (3,4)] 3 3 node1145 node1146
private theorem node1148 : Cert [(0,2), (4,7), (4,7), (6,7), (6,7)] 7 :=
  combine node29 (move 4 node537)
private theorem node1149 : Cert [(0,7), (4,7), (4,7), (6,7), (6,7)] 8 :=
  ask [(0,7), (4,7), (4,7), (6,7), (6,7)] 0 2 (move 3 node1147) node1148
private theorem node1150 : Cert [(0,3), (1,3), (5,7), (6,7), (6,7)] 7 :=
  combine node125 (move 5 node129)
private theorem node1151 : Cert [(0,0), (1,3), (1,4)] 4 :=
  combine (point 1) (move 1 node208)
private theorem node1152 : Cert [(0,3), (1,3), (1,4)] 6 :=
  ask [(0,3), (1,3), (1,4)] 0 0 (move 1 node210) node1151
private theorem node1153 : Cert [(0,3), (1,3), (1,4), (6,7), (6,7)] 8 :=
  combine node1152 (move 6 node6)
private theorem node1154 : Cert [(0,3), (1,3), (1,7), (6,7), (6,7)] 9 :=
  ask [(0,3), (1,3), (1,7), (6,7), (6,7)] 2 4 node1150 node1153
private theorem node1155 : Cert [(0,7), (1,7), (1,7), (6,7), (6,7)] 10 :=
  ask [(0,7), (1,7), (1,7), (6,7), (6,7)] 1 3 node1149 node1154
private theorem node1156 : Cert [(0,7), (1,7), (1,7), (6,7), (6,7), (7,7)] 10 :=
  combine node1155 (move 7 (point 1))
private theorem node1157 : Cert [(0,7), (1,7), (1,7), (6,7), (6,7), (7,7), (7,7)] 10 :=
  combine node1156 (move 7 (point 1))
private theorem node1158 : Cert [(0,7), (1,7), (1,7), (6,7), (6,7), (7,7), (7,7), (7,7)] 10 :=
  combine node1157 (move 7 (point 1))
private theorem node1159 : Cert [(0,7), (1,7), (1,7), (6,7), (6,7), (7,7), (7,7), (7,7), (7,7)] 10 :=
  combine node1158 (move 7 (point 1))
private theorem node1160 : Cert [(0,1), (1,6), (1,6)] 6 :=
  combine node4 (move 1 node468)
private theorem node1161 : Cert [(0,6), (1,6), (1,6)] 7 :=
  ask [(0,6), (1,6), (1,6)] 0 1 (move 2 node233) node1160
private theorem node1162 : Cert [(0,6), (1,6), (1,6), (6,6)] 7 :=
  combine node1161 (move 6 (point 1))
private theorem node1163 : Cert [(0,6), (1,6), (1,6), (6,6), (6,6)] 7 :=
  combine node1162 (move 6 (point 1))
private theorem node1164 : Cert [(0,6), (1,6), (1,6), (6,6), (6,6), (6,6)] 7 :=
  combine node1163 (move 6 (point 1))
private theorem node1165 : Cert [(0,6), (1,6), (1,6), (6,6), (6,6), (6,6), (6,7), (6,7), (6,7)] 9 :=
  combine node1164 (move 6 node11)
private theorem node1166 : Cert [(0,7), (1,7), (1,7), (6,7), (6,7), (6,7), (6,7), (6,7), (6,7)] 11 :=
  ask [(0,7), (1,7), (1,7), (6,7), (6,7), (6,7), (6,7), (6,7), (6,7)] 5 6 node1159 node1165
private theorem node1167 : Cert [(0,0), (1,5), (1,5), (1,5)] 6 :=
  combine (point 1) (move 1 node233)
private theorem node1168 : Cert [(0,5), (1,5), (1,5), (1,5)] 8 :=
  ask [(0,5), (1,5), (1,5), (1,5)] 0 0 (move 1 node483) node1167
private theorem node1169 : Cert [(0,5), (1,5), (1,5), (1,5), (6,7), (6,7), (6,7), (6,7), (6,7)] 11 :=
  combine node1168 (move 6 node963)
private theorem node1170 : Cert [(0,7), (1,7), (1,7), (1,7), (6,7), (6,7), (6,7), (6,7), (6,7)] 12 :=
  ask [(0,7), (1,7), (1,7), (1,7), (6,7), (6,7), (6,7), (6,7), (6,7)] 3 5 node1166 node1169
private theorem node1171 : Cert [(0,6), (3,6), (3,6), (6,6), (6,6)] 7 :=
  combine node593 (move 6 (point 1))
private theorem node1172 : Cert [(0,5), (3,5), (3,5), (5,5), (5,6)] 7 :=
  combine node1051 (move 5 node4)
private theorem node1173 : Cert [(0,6), (3,6), (3,6), (5,6), (5,6)] 8 :=
  ask [(0,6), (3,6), (3,6), (5,6), (5,6)] 3 5 node1171 node1172
private theorem node1174 : Cert [(0,6), (3,6), (3,6), (5,6), (5,6), (6,6)] 8 :=
  combine node1173 (move 6 (point 1))
private theorem node1175 : Cert [(0,6), (3,6), (3,6), (5,6), (5,6), (6,6), (6,6)] 8 :=
  combine node1174 (move 6 (point 1))
private theorem node1176 : Cert [(0,6), (3,6), (3,6), (5,6), (5,6), (6,6), (6,6), (6,6)] 8 :=
  combine node1175 (move 6 (point 1))
private theorem node1177 : Cert [(0,5), (3,5), (3,5), (5,5), (5,5), (5,5)] 6 :=
  combine node1052 (move 5 (point 1))
private theorem node1178 : Cert [(0,5), (3,5), (3,5), (5,5), (5,5), (5,5), (5,6), (5,6)] 8 :=
  combine node1177 (move 5 node6)
private theorem node1179 : Cert [(0,6), (3,6), (3,6), (5,6), (5,6), (5,6), (5,6), (5,6)] 9 :=
  ask [(0,6), (3,6), (3,6), (5,6), (5,6), (5,6), (5,6), (5,6)] 5 5 node1176 node1178
private theorem node1180 : Cert [(0,2), (0,2), (4,6), (5,6), (5,6)] 6 :=
  combine node31 (move 4 node129)
private theorem node1181 : Cert [(0,2), (0,2), (0,3), (5,6), (5,6)] 7 :=
  combine node210 (move 5 node6)
private theorem node1182 : Cert [(0,2), (0,2), (0,6), (5,6), (5,6)] 8 :=
  ask [(0,2), (0,2), (0,6), (5,6), (5,6)] 2 3 node1180 node1181
private theorem node1183 : Cert [(0,2), (0,2), (0,6), (5,6), (5,6), (6,6)] 8 :=
  combine node1182 (move 6 (point 1))
private theorem node1184 : Cert [(0,2), (0,2), (0,6), (5,6), (5,6), (6,6), (6,6)] 8 :=
  combine node1183 (move 6 (point 1))
private theorem node1185 : Cert [(0,2), (0,2), (0,6), (5,6), (5,6), (6,6), (6,6), (6,6)] 8 :=
  combine node1184 (move 6 (point 1))
private theorem node1186 : Cert [(0,2), (0,2), (0,5), (5,5)] 6 :=
  combine node937 (move 5 (point 1))
private theorem node1187 : Cert [(0,2), (0,2), (0,5), (5,5), (5,5)] 6 :=
  combine node1186 (move 5 (point 1))
private theorem node1188 : Cert [(0,2), (0,2), (0,5), (5,5), (5,5), (5,5)] 6 :=
  combine node1187 (move 5 (point 1))
private theorem node1189 : Cert [(0,2), (0,2), (0,5), (5,5), (5,5), (5,5), (5,6), (5,6)] 8 :=
  combine node1188 (move 5 node6)
private theorem node1190 : Cert [(0,2), (0,2), (0,6), (5,6), (5,6), (5,6), (5,6), (5,6)] 9 :=
  ask [(0,2), (0,2), (0,6), (5,6), (5,6), (5,6), (5,6), (5,6)] 5 5 node1185 node1189
private theorem node1191 : Cert [(0,6), (0,6), (0,6), (5,6), (5,6), (5,6), (5,6), (5,6)] 10 :=
  ask [(0,6), (0,6), (0,6), (5,6), (5,6), (5,6), (5,6), (5,6)] 1 2 node1179 node1190
private theorem node1192 : Cert [(0,2), (4,10), (4,10), (4,10), (9,10), (9,10), (9,10), (9,10), (9,10)] 12 :=
  combine node29 (move 4 node1191)
private theorem node1193 : Cert [(0,10), (4,10), (4,10), (4,10), (9,10), (9,10), (9,10), (9,10), (9,10)] 13 :=
  ask [(0,10), (4,10), (4,10), (4,10), (9,10), (9,10), (9,10), (9,10), (9,10)] 0 2 (move 3 node1170) node1192
private theorem node1194 : Cert [(0,4), (2,4), (4,4), (4,4)] 4 :=
  combine node171 (move 4 (point 1))
private theorem node1195 : Cert [(0,3), (2,3), (3,3), (3,4)] 4 :=
  combine node47 (move 3 node4)
private theorem node1196 : Cert [(0,4), (2,4), (3,4), (3,4)] 5 :=
  ask [(0,4), (2,4), (3,4), (3,4)] 2 3 node1194 node1195
private theorem node1197 : Cert [(0,3), (0,3), (6,10), (8,10), (9,10), (9,10)] 9 :=
  combine node79 (move 6 node1196)
private theorem node1198 : Cert [(0,3), (0,3), (0,5), (8,10), (9,10), (9,10)] 9 :=
  combine node427 (move 8 node129)
private theorem node1199 : Cert [(0,3), (0,3), (0,10), (8,10), (9,10), (9,10)] 10 :=
  ask [(0,3), (0,3), (0,10), (8,10), (9,10), (9,10)] 2 5 node1197 node1198
private theorem node1200 : Cert [(0,0), (0,0), (0,3), (0,3)] 4 :=
  combine (point 1) node80
private theorem node1201 : Cert [(0,1), (0,1), (0,3), (0,3)] 5 :=
  ask [(0,1), (0,1), (0,3), (0,3)] 1 0 node52 node1200
private theorem node1202 : Cert [(0,2), (0,4), (0,4)] 6 :=
  ask [(0,2), (0,4), (0,4)] 0 0 (move 1 node887) node232
private theorem node1203 : Cert [(0,0), (0,2), (0,4), (0,4)] 6 :=
  combine (point 1) node1202
private theorem node1204 : Cert [(0,2), (0,2), (0,4), (0,4)] 7 :=
  ask [(0,2), (0,2), (0,4), (0,4)] 0 0 (move 1 node1201) node1203
private theorem node1205 : Cert [(0,3), (0,5), (0,5)] 7 :=
  ask [(0,3), (0,5), (0,5)] 0 0 (move 1 node1202) node484
private theorem node1206 : Cert [(0,0), (0,3), (0,5), (0,5)] 7 :=
  combine (point 1) node1205
private theorem node1207 : Cert [(0,3), (0,3), (0,5), (0,5)] 8 :=
  ask [(0,3), (0,3), (0,5), (0,5)] 0 0 (move 1 node1204) node1206
private theorem node1208 : Cert [(0,3), (0,3), (0,7), (0,7)] 9 :=
  ask [(0,3), (0,3), (0,7), (0,7)] 3 5 node943 node1207
private theorem node1209 : Cert [(0,3), (0,3), (0,7), (0,7), (9,10), (9,10)] 11 :=
  combine node1208 (move 9 node6)
private theorem node1210 : Cert [(0,3), (0,3), (0,10), (0,10), (9,10), (9,10)] 12 :=
  ask [(0,3), (0,3), (0,10), (0,10), (9,10), (9,10)] 3 7 node1199 node1209
private theorem node1211 : Cert [(0,3), (0,3), (0,10), (0,10), (9,10), (9,10), (10,10)] 12 :=
  combine node1210 (move 10 (point 1))
private theorem node1212 : Cert [(0,3), (0,3), (0,10), (0,10), (9,10), (9,10), (10,10), (10,10)] 12 :=
  combine node1211 (move 10 (point 1))
private theorem node1213 : Cert [(0,3), (0,3), (0,10), (0,10), (9,10), (9,10), (10,10), (10,10), (10,10)] 12 :=
  combine node1212 (move 10 (point 1))
private theorem node1214 : Cert [(0,1), (0,1), (3,7), (3,7)] 7 :=
  combine node6 (move 3 node155)
private theorem node1215 : Cert [(0,1), (1,1), (1,2), (1,7)] 5 :=
  combine node4 (move 1 node262)
private theorem node1216 : Cert [(0,0), (0,0), (0,2), (0,7)] 5 :=
  combine (point 1) node265
private theorem node1217 : Cert [(0,1), (0,1), (0,2), (0,7)] 6 :=
  ask [(0,1), (0,1), (0,2), (0,7)] 1 0 node1215 node1216
private theorem node1218 : Cert [(0,1), (0,1), (0,7), (0,7)] 8 :=
  ask [(0,1), (0,1), (0,7), (0,7)] 2 2 node1214 node1217
private theorem node1219 : Cert [(0,2), (3,8), (3,8)] 7 :=
  combine node29 (move 3 node468)
private theorem node1220 : Cert [(0,1), (0,1), (4,7)] 4 :=
  combine node6 (move 4 node43)
private theorem node1221 : Cert [(0,1), (0,1), (0,7)] 5 :=
  ask [(0,1), (0,1), (0,7)] 2 3 node1220 node562
private theorem node1222 : Cert [(0,2), (5,8)] 4 :=
  combine node29 (move 5 node43)
private theorem node1223 : Cert [(0,2), (0,8)] 5 :=
  ask [(0,2), (0,8)] 1 4 node1222 node578
private theorem node1224 : Cert [(0,0), (0,2), (0,8)] 5 :=
  combine (point 1) node1223
private theorem node1225 : Cert [(0,2), (0,2), (0,8)] 6 :=
  ask [(0,2), (0,2), (0,8)] 0 0 (move 1 node1221) node1224
private theorem node1226 : Cert [(0,2), (0,8), (0,8)] 8 :=
  ask [(0,2), (0,8), (0,8)] 1 2 node1219 node1225
private theorem node1227 : Cert [(0,0), (0,2), (0,8), (0,8)] 8 :=
  combine (point 1) node1226
private theorem node1228 : Cert [(0,2), (0,2), (0,8), (0,8)] 9 :=
  ask [(0,2), (0,2), (0,8), (0,8)] 0 0 (move 1 node1218) node1227
private theorem node1229 : Cert [(0,3), (4,9), (4,9)] 7 :=
  combine node43 (move 4 node468)
private theorem node1230 : Cert [(0,3), (0,3), (6,9)] 6 :=
  combine node79 (move 6 node43)
private theorem node1231 : Cert [(0,3), (0,3), (0,9)] 7 :=
  ask [(0,3), (0,3), (0,9)] 2 5 node1230 node427
private theorem node1232 : Cert [(0,3), (0,9), (0,9)] 8 :=
  ask [(0,3), (0,9), (0,9)] 1 3 node1229 node1231
private theorem node1233 : Cert [(0,0), (0,3), (0,9), (0,9)] 8 :=
  combine (point 1) node1232
private theorem node1234 : Cert [(0,3), (0,3), (0,9), (0,9)] 10 :=
  ask [(0,3), (0,3), (0,9), (0,9)] 0 0 (move 1 node1228) node1233
private theorem node1235 : Cert [(0,3), (0,3), (0,9), (0,9), (9,9)] 10 :=
  combine node1234 (move 9 (point 1))
private theorem node1236 : Cert [(0,3), (0,3), (0,9), (0,9), (9,9), (9,9)] 10 :=
  combine node1235 (move 9 (point 1))
private theorem node1237 : Cert [(0,3), (0,3), (0,9), (0,9), (9,9), (9,9), (9,9)] 10 :=
  combine node1236 (move 9 (point 1))
private theorem node1238 : Cert [(0,3), (0,3), (0,9), (0,9), (9,9), (9,9), (9,9), (9,10), (9,10)] 12 :=
  combine node1237 (move 9 node6)
private theorem node1239 : Cert [(0,3), (0,3), (0,10), (0,10), (9,10), (9,10), (9,10), (9,10), (9,10)] 13 :=
  ask [(0,3), (0,3), (0,10), (0,10), (9,10), (9,10), (9,10), (9,10), (9,10)] 6 9 node1213 node1238
private theorem node1240 : Cert [(0,10), (0,10), (0,10), (0,10), (9,10), (9,10), (9,10), (9,10), (9,10)] 14 :=
  ask [(0,10), (0,10), (0,10), (0,10), (9,10), (9,10), (9,10), (9,10), (9,10)] 1 3 node1193 node1239
private theorem node1241 : Cert [(0,8), (0,8), (0,8), (0,8), (6,8), (9,10), (9,10), (9,10), (9,10)] 14 :=
  combine node927 (move 9 node76)
private theorem node1242 : Cert [(0,10), (0,10), (0,10), (0,10), (6,10), (9,10), (9,10), (9,10), (9,10)] 15 :=
  ask [(0,10), (0,10), (0,10), (0,10), (6,10), (9,10), (9,10), (9,10), (9,10)] 4 8 node1240 node1241
private theorem node1243 : Cert [(0,8), (0,8), (0,8), (0,8), (6,8), (8,8), (8,10), (8,10), (8,10)] 15 :=
  combine node929 (move 8 node33)
private theorem node1244 : Cert [(0,10), (0,10), (0,10), (0,10), (6,10), (8,10), (8,10), (8,10), (8,10)] 16 :=
  ask [(0,10), (0,10), (0,10), (0,10), (6,10), (8,10), (8,10), (8,10), (8,10)] 5 8 node1242 node1243
private theorem node1245 : Cert [(0,7), (0,7), (0,7), (6,7), (7,7), (7,7), (7,10), (7,10)] 13 :=
  combine node946 (move 7 node79)
private theorem node1246 : Cert [(0,6), (0,6), (0,6), (6,6), (6,6), (6,7), (6,10), (6,10)] 12 :=
  combine node947 (move 6 node494)
private theorem node1247 : Cert [(0,7), (0,7), (0,7), (6,7), (6,7), (6,7), (6,10), (6,10)] 14 :=
  ask [(0,7), (0,7), (0,7), (6,7), (6,7), (6,7), (6,10), (6,10)] 4 6 node1245 node1246
private theorem node1248 : Cert [(0,7), (0,7), (0,7), (6,7), (6,7), (6,7), (6,10), (6,10), (10,10)] 14 :=
  combine node1247 (move 10 (point 1))
private theorem node1249 : Cert [(0,7), (0,7), (0,7), (6,7), (7,7), (7,7), (7,9), (7,9), (7,9)] 13 :=
  combine node946 (move 7 node33)
private theorem node1250 : Cert [(0,1), (0,3), (0,3), (0,3)] 6 :=
  ask [(0,1), (0,3), (0,3), (0,3)] 0 0 (move 1 node34) node82
private theorem node1251 : Cert [(0,6), (0,6), (0,6), (6,6), (6,6), (6,7), (6,9), (6,9), (6,9)] 13 :=
  combine node947 (move 6 node1250)
private theorem node1252 : Cert [(0,7), (0,7), (0,7), (6,7), (6,7), (6,7), (6,9), (6,9), (6,9)] 14 :=
  ask [(0,7), (0,7), (0,7), (6,7), (6,7), (6,7), (6,9), (6,9), (6,9)] 4 6 node1249 node1251
private theorem node1253 : Cert [(0,7), (0,7), (0,7), (6,7), (6,7), (6,7), (6,10), (6,10), (6,10)] 15 :=
  ask [(0,7), (0,7), (0,7), (6,7), (6,7), (6,7), (6,10), (6,10), (6,10)] 8 9 node1248 node1252
private theorem node1254 : Cert [(0,1), (1,1), (1,4), (1,4), (1,4)] 6 :=
  combine node4 (move 1 node82)
private theorem node1255 : Cert [(0,0), (0,0), (0,4), (0,4), (0,4)] 6 :=
  combine (point 1) node482
private theorem node1256 : Cert [(0,1), (0,1), (0,4), (0,4), (0,4)] 7 :=
  ask [(0,1), (0,1), (0,4), (0,4), (0,4)] 1 0 node1254 node1255
private theorem node1257 : Cert [(0,5), (0,5), (0,5), (0,5), (6,7), (6,7), (6,10), (6,10), (6,10)] 15 :=
  combine node487 (move 6 node1256)
private theorem node1258 : Cert [(0,7), (0,7), (0,7), (0,7), (6,7), (6,7), (6,10), (6,10), (6,10)] 16 :=
  ask [(0,7), (0,7), (0,7), (0,7), (6,7), (6,7), (6,10), (6,10), (6,10)] 3 5 node1253 node1257
private theorem node1259 : Cert [(0,10), (0,10), (0,10), (0,10), (6,10), (6,10), (6,10), (6,10), (6,10)] 17 :=
  ask [(0,10), (0,10), (0,10), (0,10), (6,10), (6,10), (6,10), (6,10), (6,10)] 5 7 node1244 node1258
private theorem node1260 : Cert [(0,11), (0,11), (0,11), (0,11), (6,11), (6,11), (6,11), (6,11), (6,11)] 18 :=
  ask [(0,11), (0,11), (0,11), (0,11), (6,11), (6,11), (6,11), (6,11), (6,11)] 8 10 node1143 node1259
private theorem node1261 : Cert [(0,12), (0,12), (0,12), (0,12), (6,12), (6,12), (6,12), (6,12), (6,12)] 19 :=
  ask [(0,12), (0,12), (0,12), (0,12), (6,12), (6,12), (6,12), (6,12), (6,12)] 8 11 node1142 node1260
private theorem node1262 : Cert [(0,13), (0,13), (0,13), (0,13), (6,13), (6,13), (6,13), (6,13), (6,13)] 20 :=
  ask [(0,13), (0,13), (0,13), (0,13), (6,13), (6,13), (6,13), (6,13), (6,13)] 8 12 node704 node1261
private theorem node1263 : Cert [(0,3), (0,3), (2,3), (3,3)] 5 :=
  combine node604 (move 3 (point 1))
private theorem node1264 : Cert [(0,3), (0,3), (2,3), (3,3), (3,3)] 5 :=
  combine node1263 (move 3 (point 1))
private theorem node1265 : Cert [(0,3), (0,3), (2,3), (3,3), (3,3), (3,3)] 5 :=
  combine node1264 (move 3 (point 1))
private theorem node1266 : Cert [(0,2), (0,2), (2,2), (2,2), (2,3), (2,3)] 5 :=
  combine node31 (move 2 node26)
private theorem node1267 : Cert [(0,3), (0,3), (2,3), (2,3), (2,3), (2,3)] 6 :=
  ask [(0,3), (0,3), (2,3), (2,3), (2,3), (2,3)] 3 2 node1265 node1266
private theorem node1268 : Cert [(0,1), (2,5), (4,5), (4,5), (4,5), (4,5)] 6 :=
  combine node4 (move 2 node370)
private theorem node1269 : Cert [(0,5), (2,5), (4,5), (4,5), (4,5), (4,5)] 7 :=
  ask [(0,5), (2,5), (4,5), (4,5), (4,5), (4,5)] 0 1 (move 2 node1267) node1268
private theorem node1270 : Cert [(0,3), (2,3), (3,3), (3,5), (3,5), (3,5)] 7 :=
  combine node47 (move 3 node33)
private theorem node1271 : Cert [(0,5), (2,5), (3,5), (3,5), (3,5), (3,5)] 8 :=
  ask [(0,5), (2,5), (3,5), (3,5), (3,5), (3,5)] 2 3 node1269 node1270
private theorem node1272 : Cert [(0,3), (6,9), (7,9), (7,9), (7,9), (7,9)] 8 :=
  combine node43 (move 6 node336)
private theorem node1273 : Cert [(0,9), (6,9), (7,9), (7,9), (7,9), (7,9)] 9 :=
  ask [(0,9), (6,9), (7,9), (7,9), (7,9), (7,9)] 0 3 (move 4 node1271) node1272
private theorem node1274 : Cert [(0,1), (1,5)] 4 :=
  combine node4 (move 1 node105)
private theorem node1275 : Cert [(0,5), (1,5)] 5 :=
  ask [(0,5), (1,5)] 0 1 (move 2 node79) node1274
private theorem node1276 : Cert [(0,5), (1,5), (7,9), (7,9), (7,9), (7,9)] 10 :=
  combine node1275 (move 7 node77)
private theorem node1277 : Cert [(0,9), (1,9), (7,9), (7,9), (7,9), (7,9)] 11 :=
  ask [(0,9), (1,9), (7,9), (7,9), (7,9), (7,9)] 1 5 node1273 node1276
private theorem node1278 : Cert [(0,1), (6,15), (7,15), (13,15), (13,15), (13,15), (13,15)] 12 :=
  combine node4 (move 6 node1277)
private theorem node1279 : Cert [(0,3), (6,8), (6,8), (6,8), (6,8)] 7 :=
  combine node43 (move 6 node77)
private theorem node1280 : Cert [(0,8), (6,8), (6,8), (6,8), (6,8)] 8 :=
  ask [(0,8), (6,8), (6,8), (6,8), (6,8)] 0 3 (move 4 node180) node1279
private theorem node1281 : Cert [(0,1), (0,5), (7,15), (13,15), (13,15), (13,15), (13,15)] 12 :=
  combine node433 (move 7 node1280)
private theorem node1282 : Cert [(0,1), (0,15), (7,15), (13,15), (13,15), (13,15), (13,15)] 13 :=
  ask [(0,1), (0,15), (7,15), (13,15), (13,15), (13,15), (13,15)] 1 5 node1278 node1281
private theorem node1283 : Cert [(0,6), (1,6)] 5 :=
  ask [(0,6), (1,6)] 1 4 node282 node198
private theorem node1284 : Cert [(0,4), (6,11)] 6 :=
  combine node105 (move 6 node136)
private theorem node1285 : Cert [(0,11), (6,11)] 7 :=
  ask [(0,11), (6,11)] 0 4 (move 5 node1283) node1284
private theorem node1286 : Cert [(0,0), (0,11), (6,11)] 7 :=
  combine (point 1) node1285
private theorem node1287 : Cert [(0,7)] 3 :=
  ask [(0,7)] 0 3 (move 4 node43) node43
private theorem node1288 : Cert [(0,7), (7,7)] 3 :=
  combine node1287 (move 7 (point 1))
private theorem node1289 : Cert [(0,7), (6,7)] 4 :=
  ask [(0,7), (6,7)] 1 6 node1288 node281
private theorem node1290 : Cert [(0,7), (2,7)] 6 :=
  ask [(0,7), (2,7)] 1 5 node1289 node299
private theorem node1291 : Cert [(0,4), (7,12)] 6 :=
  combine node105 (move 7 node136)
private theorem node1292 : Cert [(0,12), (7,12)] 7 :=
  ask [(0,12), (7,12)] 0 4 (move 5 node1290) node1291
private theorem node1293 : Cert [(0,0), (0,12), (7,12)] 7 :=
  combine (point 1) node1292
private theorem node1294 : Cert [(0,1), (0,12), (7,12)] 8 :=
  ask [(0,1), (0,12), (7,12)] 0 0 (move 1 node1286) node1293
private theorem node1295 : Cert [(0,1), (0,12), (7,12), (12,12), (12,15), (12,15), (12,15)] 13 :=
  combine node1294 (move 12 node82)
private theorem node1296 : Cert [(0,1), (0,15), (7,15), (12,15), (12,15), (12,15), (12,15)] 14 :=
  ask [(0,1), (0,15), (7,15), (12,15), (12,15), (12,15), (12,15)] 3 12 node1282 node1295
private theorem node1297 : Cert [(0,3), (3,3), (3,6)] 4 :=
  combine node43 (move 3 node78)
private theorem node1298 : Cert [(0,2), (2,2), (2,6)] 5 :=
  combine node29 (move 2 node154)
private theorem node1299 : Cert [(0,3), (2,3), (2,6)] 6 :=
  ask [(0,3), (2,3), (2,6)] 1 2 node1297 node1298
private theorem node1300 : Cert [(0,6), (2,6), (2,6)] 7 :=
  ask [(0,6), (2,6), (2,6)] 1 3 node132 node1299
private theorem node1301 : Cert [(0,3), (6,10), (6,10)] 7 :=
  combine node43 (move 6 node155)
private theorem node1302 : Cert [(0,10), (6,10), (6,10)] 8 :=
  ask [(0,10), (6,10), (6,10)] 0 3 (move 4 node1300) node1301
private theorem node1303 : Cert [(0,0), (0,10), (6,10), (6,10)] 8 :=
  combine (point 1) node1302
private theorem node1304 : Cert [(0,5), (9,11)] 5 :=
  combine node136 (move 9 node29)
private theorem node1305 : Cert [(0,11), (9,11)] 6 :=
  ask [(0,11), (9,11)] 0 5 (move 6 node589) node1304
private theorem node1306 : Cert [(0,11), (9,11), (11,11)] 6 :=
  combine node1305 (move 11 (point 1))
private theorem node1307 : Cert [(0,4), (9,10), (9,10)] 5 :=
  combine node105 (move 9 node6)
private theorem node1308 : Cert [(0,10), (9,10), (9,10)] 6 :=
  ask [(0,10), (9,10), (9,10)] 0 4 (move 5 node131) node1307
private theorem node1309 : Cert [(0,11), (9,11), (9,11)] 7 :=
  ask [(0,11), (9,11), (9,11)] 2 10 node1306 node1308
private theorem node1310 : Cert [(0,8)] 4 :=
  ask [(0,8)] 0 3 (move 4 node105) node43
private theorem node1311 : Cert [(0,8), (8,8)] 4 :=
  combine node1310 (move 8 (point 1))
private theorem node1312 : Cert [(0,8), (8,8), (8,11)] 6 :=
  combine node1311 (move 8 node43)
private theorem node1313 : Cert [(0,7), (7,7), (7,11)] 6 :=
  combine node1288 (move 7 node105)
private theorem node1314 : Cert [(0,8), (7,8), (7,11)] 7 :=
  ask [(0,8), (7,8), (7,11)] 1 7 node1312 node1313
private theorem node1315 : Cert [(0,11), (7,11), (7,11)] 8 :=
  ask [(0,11), (7,11), (7,11)] 1 8 node1309 node1314
private theorem node1316 : Cert [(0,0), (0,11), (7,11), (7,11)] 8 :=
  combine (point 1) node1315
private theorem node1317 : Cert [(0,1), (0,11), (7,11), (7,11)] 9 :=
  ask [(0,1), (0,11), (7,11), (7,11)] 0 0 (move 1 node1303) node1316
private theorem node1318 : Cert [(0,1), (0,11), (7,11), (7,11), (12,15), (12,15), (12,15)] 14 :=
  combine node1317 (move 12 node81)
private theorem node1319 : Cert [(0,1), (0,15), (7,15), (7,15), (12,15), (12,15), (12,15)] 15 :=
  ask [(0,1), (0,15), (7,15), (7,15), (12,15), (12,15), (12,15)] 3 11 node1296 node1318
private theorem node1320 : Cert [(0,1), (0,6), (0,6), (9,15), (12,15), (12,15), (12,15)] 14 :=
  combine node495 (move 9 node594)
private theorem node1321 : Cert [(0,0), (0,5), (3,5)] 5 :=
  combine (point 1) node589
private theorem node1322 : Cert [(0,1), (0,6), (4,6)] 6 :=
  ask [(0,1), (0,6), (4,6)] 0 0 (move 1 node1321) node219
private theorem node1323 : Cert [(0,1), (0,6), (4,6), (7,8)] 7 :=
  combine node1322 (move 7 node4)
private theorem node1324 : Cert [(0,1), (3,6), (4,6), (4,6)] 6 :=
  combine node4 (move 3 node330)
private theorem node1325 : Cert [(0,1), (0,2), (4,6), (4,6)] 6 :=
  combine node66 (move 4 node31)
private theorem node1326 : Cert [(0,1), (0,6), (4,6), (4,6)] 7 :=
  ask [(0,1), (0,6), (4,6), (4,6)] 1 2 node1324 node1325
private theorem node1327 : Cert [(0,1), (0,6), (4,6), (4,8)] 8 :=
  ask [(0,1), (0,6), (4,6), (4,8)] 3 6 node1323 node1326
private theorem node1328 : Cert [(0,1), (0,3), (0,3), (6,8)] 7 :=
  combine node887 (move 6 node29)
private theorem node1329 : Cert [(0,1), (0,3), (0,3), (4,5)] 6 :=
  combine node887 (move 4 node4)
private theorem node1330 : Cert [(0,1), (0,3), (0,3), (0,5)] 7 :=
  ask [(0,1), (0,3), (0,3), (0,5)] 3 3 node1329 node1250
private theorem node1331 : Cert [(0,1), (0,3), (0,3), (0,8)] 8 :=
  ask [(0,1), (0,3), (0,3), (0,8)] 3 5 node1328 node1330
private theorem node1332 : Cert [(0,1), (0,6), (0,6), (0,8)] 9 :=
  ask [(0,1), (0,6), (0,6), (0,8)] 2 3 node1327 node1331
private theorem node1333 : Cert [(0,1), (0,6), (0,6), (0,8), (12,15), (12,15), (12,15)] 14 :=
  combine node1332 (move 12 node81)
private theorem node1334 : Cert [(0,1), (0,6), (0,6), (0,15), (12,15), (12,15), (12,15)] 15 :=
  ask [(0,1), (0,6), (0,6), (0,15), (12,15), (12,15), (12,15)] 3 8 node1320 node1333
private theorem node1335 : Cert [(0,1), (0,15), (0,15), (0,15), (12,15), (12,15), (12,15)] 16 :=
  ask [(0,1), (0,15), (0,15), (0,15), (12,15), (12,15), (12,15)] 2 6 node1319 node1334
private theorem node1336 : Cert [(0,3), (5,10), (5,10)] 7 :=
  combine node43 (move 5 node468)
private theorem node1337 : Cert [(0,10), (5,10), (5,10)] 8 :=
  ask [(0,10), (5,10), (5,10)] 0 3 (move 4 node1161) node1336
private theorem node1338 : Cert [(0,10), (5,10), (5,10), (10,10)] 8 :=
  combine node1337 (move 10 (point 1))
private theorem node1339 : Cert [(0,10), (5,10), (5,10), (10,10), (10,14), (10,14)] 13 :=
  combine node1338 (move 10 node155)
private theorem node1340 : Cert [(0,4), (7,9)] 5 :=
  combine node105 (move 7 node29)
private theorem node1341 : Cert [(0,9), (7,9)] 6 :=
  ask [(0,9), (7,9)] 0 4 (move 5 node170) node1340
private theorem node1342 : Cert [(0,9), (7,9), (9,9)] 6 :=
  combine node1341 (move 9 (point 1))
private theorem node1343 : Cert [(0,9), (7,9), (7,9)] 7 :=
  ask [(0,9), (7,9), (7,9)] 2 8 node1342 node341
private theorem node1344 : Cert [(0,6), (6,6), (6,9)] 5 :=
  combine node281 (move 6 node43)
private theorem node1345 : Cert [(0,5), (5,5), (5,9)] 6 :=
  combine node137 (move 5 node105)
private theorem node1346 : Cert [(0,6), (5,6), (5,9)] 7 :=
  ask [(0,6), (5,6), (5,9)] 1 5 node1344 node1345
private theorem node1347 : Cert [(0,9), (5,9), (5,9)] 8 :=
  ask [(0,9), (5,9), (5,9)] 1 6 node1343 node1346
private theorem node1348 : Cert [(0,9), (5,9), (5,9), (9,9)] 8 :=
  combine node1347 (move 9 (point 1))
private theorem node1349 : Cert [(0,9), (5,9), (5,9), (9,9), (9,14), (9,14)] 13 :=
  combine node1348 (move 9 node468)
private theorem node1350 : Cert [(0,10), (5,10), (5,10), (9,10), (9,14), (9,14)] 14 :=
  ask [(0,10), (5,10), (5,10), (9,10), (9,14), (9,14)] 3 9 node1339 node1349
private theorem node1351 : Cert [(0,0), (0,10), (5,10), (5,10), (9,10), (9,14), (9,14)] 14 :=
  combine (point 1) node1350
private theorem node1352 : Cert [(0,0), (0,0), (0,4), (0,4)] 5 :=
  combine (point 1) node232
private theorem node1353 : Cert [(0,2), (0,2), (2,2), (2,2), (2,6), (2,6)] 8 :=
  combine node31 (move 2 node1352)
private theorem node1354 : Cert [(0,1), (0,5), (0,5)] 6 :=
  ask [(0,1), (0,5), (0,5)] 1 1 node102 node441
private theorem node1355 : Cert [(0,0), (0,1), (0,5), (0,5)] 6 :=
  combine (point 1) node1354
private theorem node1356 : Cert [(0,1), (0,1), (1,1), (1,2), (1,6), (1,6)] 8 :=
  combine node6 (move 1 node1355)
private theorem node1357 : Cert [(0,2), (0,2), (1,2), (1,2), (1,6), (1,6)] 9 :=
  ask [(0,2), (0,2), (1,2), (1,2), (1,6), (1,6)] 2 1 node1353 node1356
private theorem node1358 : Cert [(0,1), (1,1), (1,1), (1,5), (1,5)] 6 :=
  combine node4 (move 1 node1352)
private theorem node1359 : Cert [(0,0), (0,0), (0,1), (0,5), (0,5)] 6 :=
  combine (point 1) node1355
private theorem node1360 : Cert [(0,1), (0,1), (0,1), (0,5), (0,5)] 7 :=
  ask [(0,1), (0,1), (0,1), (0,5), (0,5)] 1 0 node1358 node1359
private theorem node1361 : Cert [(0,1), (0,1), (3,5), (4,5)] 5 :=
  combine node6 (move 3 node21)
private theorem node1362 : Cert [(0,1), (0,1), (0,2), (4,5)] 4 :=
  combine node60 (move 4 node4)
private theorem node1363 : Cert [(0,1), (0,1), (0,5), (4,5)] 6 :=
  ask [(0,1), (0,1), (0,5), (4,5)] 2 2 node1361 node1362
private theorem node1364 : Cert [(0,1), (0,1), (0,5), (0,5)] 7 :=
  ask [(0,1), (0,1), (0,5), (0,5)] 3 3 node1363 node1201
private theorem node1365 : Cert [(0,0), (1,2), (1,2), (1,6), (1,6)] 7 :=
  combine (point 1) (move 1 node1364)
private theorem node1366 : Cert [(0,2), (1,2), (1,2), (1,6), (1,6)] 8 :=
  ask [(0,2), (1,2), (1,2), (1,6), (1,6)] 0 0 (move 1 node1360) node1365
private theorem node1367 : Cert [(0,1), (2,4), (3,4), (3,4), (3,8), (3,8)] 9 :=
  combine node4 (move 2 node1366)
private theorem node1368 : Cert [(0,4), (2,4), (3,4), (3,4), (3,8), (3,8)] 10 :=
  ask [(0,4), (2,4), (3,4), (3,4), (3,8), (3,8)] 0 1 (move 2 node1357) node1367
private theorem node1369 : Cert [(0,2), (5,7), (6,7), (6,7), (6,11), (6,11)] 10 :=
  combine node29 (move 5 node1366)
private theorem node1370 : Cert [(0,7), (5,7), (6,7), (6,7), (6,11), (6,11)] 11 :=
  ask [(0,7), (5,7), (6,7), (6,7), (6,11), (6,11)] 0 2 (move 3 node1368) node1369
private theorem node1371 : Cert [(0,4), (2,4), (6,7), (6,7), (6,11), (6,11)] 11 :=
  combine node170 (move 6 node1364)
private theorem node1372 : Cert [(0,7), (2,7), (6,7), (6,7), (6,11), (6,11)] 12 :=
  ask [(0,7), (2,7), (6,7), (6,7), (6,11), (6,11)] 1 4 node1370 node1371
private theorem node1373 : Cert [(0,5), (2,5), (2,5), (6,7), (6,11), (6,11)] 12 :=
  combine node103 (move 6 node1354)
private theorem node1374 : Cert [(0,7), (2,7), (2,7), (6,7), (6,11), (6,11)] 13 :=
  ask [(0,7), (2,7), (2,7), (6,7), (6,11), (6,11)] 2 5 node1372 node1373
private theorem node1375 : Cert [(0,5), (0,5), (5,5), (5,9), (5,9)] 10 :=
  combine node468 (move 5 node232)
private theorem node1376 : Cert [(0,4), (0,4), (4,4), (4,9), (4,9)] 10 :=
  combine node155 (move 4 node484)
private theorem node1377 : Cert [(0,5), (0,5), (4,5), (4,9), (4,9)] 11 :=
  ask [(0,5), (0,5), (4,5), (4,9), (4,9)] 2 4 node1375 node1376
private theorem node1378 : Cert [(0,3), (6,11), (6,11), (10,11), (10,15), (10,15)] 13 :=
  combine node43 (move 6 node1377)
private theorem node1379 : Cert [(0,11), (6,11), (6,11), (10,11), (10,15), (10,15)] 14 :=
  ask [(0,11), (6,11), (6,11), (10,11), (10,15), (10,15)] 0 3 (move 4 node1374) node1378
private theorem node1380 : Cert [(0,0), (0,11), (6,11), (6,11), (10,11), (10,15), (10,15)] 14 :=
  combine (point 1) node1379
private theorem node1381 : Cert [(0,1), (0,11), (6,11), (6,11), (10,11), (10,15), (10,15)] 15 :=
  ask [(0,1), (0,11), (6,11), (6,11), (10,11), (10,15), (10,15)] 0 0 (move 1 node1351) node1380
private theorem node1382 : Cert [(0,3), (3,3), (3,7), (3,7)] 7 :=
  combine node43 (move 3 node232)
private theorem node1383 : Cert [(0,2), (2,2), (2,7), (2,7)] 7 :=
  combine node29 (move 2 node484)
private theorem node1384 : Cert [(0,3), (2,3), (2,7), (2,7)] 8 :=
  ask [(0,3), (2,3), (2,7), (2,7)] 1 2 node1382 node1383
private theorem node1385 : Cert [(0,3), (0,3), (6,9), (8,9), (8,13), (8,13)] 12 :=
  combine node79 (move 6 node1384)
private theorem node1386 : Cert [(0,3), (0,3), (0,5), (8,9), (8,13), (8,13)] 12 :=
  combine node427 (move 8 node1354)
private theorem node1387 : Cert [(0,3), (0,3), (0,9), (8,9), (8,13), (8,13)] 13 :=
  ask [(0,3), (0,3), (0,9), (8,9), (8,13), (8,13)] 2 5 node1385 node1386
private theorem node1388 : Cert [(0,1), (2,5), (2,5), (2,11), (10,11), (10,15), (10,15)] 14 :=
  combine node4 (move 2 node1387)
private theorem node1389 : Cert [(0,2), (5,8), (7,8), (7,12), (7,12)] 10 :=
  combine node29 (move 5 node1384)
private theorem node1390 : Cert [(0,2), (0,4), (7,8), (7,12), (7,12)] 10 :=
  combine node578 (move 7 node1354)
private theorem node1391 : Cert [(0,2), (0,8), (7,8), (7,12), (7,12)] 11 :=
  ask [(0,2), (0,8), (7,8), (7,12), (7,12)] 1 4 node1389 node1390
private theorem node1392 : Cert [(0,1), (0,1), (3,5), (3,11), (10,11), (10,15), (10,15)] 13 :=
  combine node6 (move 3 node1391)
private theorem node1393 : Cert [(0,5), (5,5), (5,9), (5,9)] 8 :=
  combine node137 (move 5 node155)
private theorem node1394 : Cert [(0,4), (4,4), (4,9), (4,9)] 8 :=
  combine node106 (move 4 node468)
private theorem node1395 : Cert [(0,5), (4,5), (4,9), (4,9)] 9 :=
  ask [(0,5), (4,5), (4,9), (4,9)] 1 4 node1393 node1394
private theorem node1396 : Cert [(0,1), (0,1), (0,2), (6,11), (10,11), (10,15), (10,15)] 12 :=
  combine node60 (move 6 node1395)
private theorem node1397 : Cert [(0,1), (1,1), (1,2), (1,5)] 5 :=
  combine node4 (move 1 node842)
private theorem node1398 : Cert [(0,0), (0,0), (0,2), (0,5)] 5 :=
  combine (point 1) node936
private theorem node1399 : Cert [(0,1), (0,1), (0,2), (0,5)] 6 :=
  ask [(0,1), (0,1), (0,2), (0,5)] 1 0 node1397 node1398
private theorem node1400 : Cert [(0,1), (0,1), (0,2), (0,5), (10,11), (10,15), (10,15)] 12 :=
  combine node1399 (move 10 node1354)
private theorem node1401 : Cert [(0,1), (0,1), (0,2), (0,11), (10,11), (10,15), (10,15)] 13 :=
  ask [(0,1), (0,1), (0,2), (0,11), (10,11), (10,15), (10,15)] 3 5 node1396 node1400
private theorem node1402 : Cert [(0,1), (0,1), (0,5), (0,11), (10,11), (10,15), (10,15)] 14 :=
  ask [(0,1), (0,1), (0,5), (0,11), (10,11), (10,15), (10,15)] 2 2 node1392 node1401
private theorem node1403 : Cert [(0,1), (0,5), (0,5), (0,11), (10,11), (10,15), (10,15)] 15 :=
  ask [(0,1), (0,5), (0,5), (0,11), (10,11), (10,15), (10,15)] 1 1 node1388 node1402
private theorem node1404 : Cert [(0,1), (0,11), (0,11), (0,11), (10,11), (10,15), (10,15)] 16 :=
  ask [(0,1), (0,11), (0,11), (0,11), (10,11), (10,15), (10,15)] 2 5 node1381 node1403
private theorem node1405 : Cert [(0,1), (0,15), (0,15), (0,15), (10,15), (10,15), (10,15)] 17 :=
  ask [(0,1), (0,15), (0,15), (0,15), (10,15), (10,15), (10,15)] 4 11 node1335 node1404
private theorem node1406 : Cert [(0,1), (0,15), (0,15), (0,15), (10,15), (10,15), (10,15), (15,15)] 17 :=
  combine node1405 (move 15 (point 1))
private theorem node1407 : Cert [(0,0), (0,4), (0,4), (0,4), (0,4)] 7 :=
  combine (point 1) node483
private theorem node1408 : Cert [(0,4), (0,4), (0,4), (0,4), (0,4)] 8 :=
  ask [(0,4), (0,4), (0,4), (0,4), (0,4)] 0 0 (move 1 node91) node1407
private theorem node1409 : Cert [(0,0), (0,4), (0,4), (0,4), (0,4), (0,4)] 8 :=
  combine (point 1) node1408
private theorem node1410 : Cert [(0,4), (0,4), (0,4), (0,4), (0,4), (0,4)] 9 :=
  ask [(0,4), (0,4), (0,4), (0,4), (0,4), (0,4)] 0 0 (move 1 node86) node1409
private theorem node1411 : Cert [(0,0), (0,4), (0,4), (0,4), (0,4), (0,4), (0,4)] 9 :=
  combine (point 1) node1410
private theorem node1412 : Cert [(0,4), (0,4), (0,4), (0,4), (0,4), (0,4), (0,4)] 10 :=
  ask [(0,4), (0,4), (0,4), (0,4), (0,4), (0,4), (0,4)] 0 0 (move 1 node88) node1411
private theorem node1413 : Cert [(0,0), (1,5), (1,5), (1,5), (1,5)] 7 :=
  combine (point 1) (move 1 node483)
private theorem node1414 : Cert [(0,5), (1,5), (1,5), (1,5), (1,5)] 9 :=
  ask [(0,5), (1,5), (1,5), (1,5), (1,5)] 0 0 (move 1 node1408) node1413
private theorem node1415 : Cert [(0,0), (0,5), (1,5), (1,5), (1,5), (1,5)] 9 :=
  combine (point 1) node1414
private theorem node1416 : Cert [(0,5), (0,5), (1,5), (1,5), (1,5), (1,5)] 10 :=
  ask [(0,5), (0,5), (1,5), (1,5), (1,5), (1,5)] 0 0 (move 1 node1410) node1415
private theorem node1417 : Cert [(0,0), (0,5), (0,5), (1,5), (1,5), (1,5), (1,5)] 10 :=
  combine (point 1) node1416
private theorem node1418 : Cert [(0,5), (0,5), (0,5), (1,5), (1,5), (1,5), (1,5)] 11 :=
  ask [(0,5), (0,5), (0,5), (1,5), (1,5), (1,5), (1,5)] 0 0 (move 1 node1412) node1417
private theorem node1419 : Cert [(0,6), (2,6), (2,6), (2,6)] 8 :=
  ask [(0,6), (2,6), (2,6), (2,6)] 0 1 (move 2 node483) node903
private theorem node1420 : Cert [(0,6), (2,6), (2,6), (2,6), (6,6)] 8 :=
  combine node1419 (move 6 (point 1))
private theorem node1421 : Cert [(0,6), (2,6), (2,6), (2,6), (2,6)] 9 :=
  ask [(0,6), (2,6), (2,6), (2,6), (2,6)] 4 5 node1420 node788
private theorem node1422 : Cert [(0,0), (0,6), (2,6), (2,6), (2,6), (2,6)] 9 :=
  combine (point 1) node1421
private theorem node1423 : Cert [(0,6), (0,6), (2,6), (2,6), (2,6), (2,6)] 11 :=
  ask [(0,6), (0,6), (2,6), (2,6), (2,6), (2,6)] 0 0 (move 1 node1416) node1422
private theorem node1424 : Cert [(0,0), (0,6), (0,6), (2,6), (2,6), (2,6), (2,6)] 11 :=
  combine (point 1) node1423
private theorem node1425 : Cert [(0,6), (0,6), (0,6), (2,6), (2,6), (2,6), (2,6)] 12 :=
  ask [(0,6), (0,6), (0,6), (2,6), (2,6), (2,6), (2,6)] 0 0 (move 1 node1418) node1424
private theorem node1426 : Cert [(0,0), (1,5), (1,5)] 5 :=
  combine (point 1) (move 1 node155)
private theorem node1427 : Cert [(0,5), (1,5), (1,5)] 7 :=
  ask [(0,5), (1,5), (1,5)] 0 0 (move 1 node233) node1426
private theorem node1428 : Cert [(0,0), (0,5), (1,5), (1,5)] 7 :=
  combine (point 1) node1427
private theorem node1429 : Cert [(0,5), (0,5), (1,5), (1,5)] 8 :=
  ask [(0,5), (0,5), (1,5), (1,5)] 0 0 (move 1 node483) node1428
private theorem node1430 : Cert [(0,1), (0,4), (4,4), (4,7)] 6 :=
  combine node574 (move 4 node78)
private theorem node1431 : Cert [(0,1), (0,3), (3,3), (3,7)] 6 :=
  combine node557 (move 3 node154)
private theorem node1432 : Cert [(0,1), (0,4), (3,4), (3,7)] 7 :=
  ask [(0,1), (0,4), (3,4), (3,7)] 2 3 node1430 node1431
private theorem node1433 : Cert [(0,1), (0,7), (3,7), (3,7)] 8 :=
  ask [(0,1), (0,7), (3,7), (3,7)] 2 4 node230 node1432
private theorem node1434 : Cert [(0,7), (0,7), (3,7), (3,7)] 9 :=
  ask [(0,7), (0,7), (3,7), (3,7)] 0 1 (move 2 node1429) node1433
private theorem node1435 : Cert [(0,7), (0,7), (3,7), (3,7), (7,7)] 9 :=
  combine node1434 (move 7 (point 1))
private theorem node1436 : Cert [(0,7), (0,7), (3,7), (3,7), (3,7)] 10 :=
  ask [(0,7), (0,7), (3,7), (3,7), (3,7)] 4 6 node1435 node162
private theorem node1437 : Cert [(0,7), (0,7), (3,7), (3,7), (3,7), (7,7)] 10 :=
  combine node1436 (move 7 (point 1))
private theorem node1438 : Cert [(0,4), (0,4), (3,4), (4,4)] 5 :=
  combine node874 (move 4 (point 1))
private theorem node1439 : Cert [(0,4), (0,4), (3,4), (4,4), (4,4)] 5 :=
  combine node1438 (move 4 (point 1))
private theorem node1440 : Cert [(0,4), (0,4), (3,4), (4,4), (4,4), (4,4)] 5 :=
  combine node1439 (move 4 (point 1))
private theorem node1441 : Cert [(0,3), (0,3), (3,3), (3,3), (3,4), (3,4)] 6 :=
  combine node535 (move 3 node6)
private theorem node1442 : Cert [(0,4), (0,4), (3,4), (3,4), (3,4), (3,4)] 7 :=
  ask [(0,4), (0,4), (3,4), (3,4), (3,4), (3,4)] 3 3 node1440 node1441
private theorem node1443 : Cert [(0,0), (0,5), (4,5), (4,5), (4,5), (4,5)] 6 :=
  combine (point 1) node401
private theorem node1444 : Cert [(0,0), (0,6), (5,6), (5,6), (5,6), (5,6)] 6 :=
  combine (point 1) node372
private theorem node1445 : Cert [(0,1), (0,6), (5,6), (5,6), (5,6), (5,6)] 7 :=
  ask [(0,1), (0,6), (5,6), (5,6), (5,6), (5,6)] 0 0 (move 1 node1443) node1444
private theorem node1446 : Cert [(0,6), (0,6), (5,6), (5,6), (5,6), (5,6)] 8 :=
  ask [(0,6), (0,6), (5,6), (5,6), (5,6), (5,6)] 0 1 (move 2 node1442) node1445
private theorem node1447 : Cert [(0,4), (0,4), (3,4), (5,6), (5,6), (5,6)] 7 :=
  combine node874 (move 5 node11)
private theorem node1448 : Cert [(0,6), (0,6), (3,6), (5,6), (5,6), (5,6)] 9 :=
  ask [(0,6), (0,6), (3,6), (5,6), (5,6), (5,6)] 2 4 node1446 node1447
private theorem node1449 : Cert [(0,0), (0,0), (0,2), (0,2)] 3 :=
  combine (point 1) node32
private theorem node1450 : Cert [(0,2), (1,2), (2,2), (2,2), (2,4), (2,4)] 6 :=
  combine node21 (move 2 node1449)
private theorem node1451 : Cert [(0,0), (0,1), (0,3), (0,3)] 5 :=
  combine (point 1) node887
private theorem node1452 : Cert [(0,0), (0,0), (0,1), (0,3), (0,3)] 5 :=
  combine (point 1) node1451
private theorem node1453 : Cert [(0,1), (1,1), (1,1), (1,2), (1,4), (1,4)] 6 :=
  combine node4 (move 1 node1452)
private theorem node1454 : Cert [(0,2), (1,2), (1,2), (1,2), (1,4), (1,4)] 7 :=
  ask [(0,2), (1,2), (1,2), (1,2), (1,4), (1,4)] 2 1 node1450 node1453
private theorem node1455 : Cert [(0,1), (0,1), (0,1), (0,3), (3,3)] 4 :=
  combine node560 (move 3 (point 1))
private theorem node1456 : Cert [(0,1), (0,1), (0,1), (0,3), (0,3)] 6 :=
  ask [(0,1), (0,1), (0,1), (0,3), (0,3)] 4 2 node1455 node766
private theorem node1457 : Cert [(0,1), (3,4), (3,4), (3,4), (3,6), (3,6)] 7 :=
  combine node4 (move 3 node1456)
private theorem node1458 : Cert [(0,4), (3,4), (3,4), (3,4), (3,6), (3,6)] 8 :=
  ask [(0,4), (3,4), (3,4), (3,4), (3,6), (3,6)] 0 1 (move 2 node1454) node1457
private theorem node1459 : Cert [(0,2), (0,2), (3,4), (3,4), (3,6), (3,6)] 8 :=
  combine node31 (move 3 node1201)
private theorem node1460 : Cert [(0,4), (0,4), (3,4), (3,4), (3,6), (3,6)] 9 :=
  ask [(0,4), (0,4), (3,4), (3,4), (3,6), (3,6)] 1 2 node1458 node1459
private theorem node1461 : Cert [(0,6), (0,6), (3,6), (3,6), (3,6), (3,6)] 10 :=
  ask [(0,6), (0,6), (3,6), (3,6), (3,6), (3,6)] 3 4 node1448 node1460
private theorem node1462 : Cert [(0,7), (0,7), (3,7), (3,7), (3,7), (3,7)] 11 :=
  ask [(0,7), (0,7), (3,7), (3,7), (3,7), (3,7)] 5 6 node1437 node1461
private theorem node1463 : Cert [(0,0), (0,7), (0,7), (3,7), (3,7), (3,7), (3,7)] 11 :=
  combine (point 1) node1462
private theorem node1464 : Cert [(0,7), (0,7), (0,7), (3,7), (3,7), (3,7), (3,7)] 13 :=
  ask [(0,7), (0,7), (0,7), (3,7), (3,7), (3,7), (3,7)] 0 0 (move 1 node1425) node1463
private theorem node1465 : Cert [(0,3), (2,3), (3,3), (3,3), (3,5)] 5 :=
  combine node46 (move 3 node59)
private theorem node1466 : Cert [(0,2), (2,2), (2,2), (2,3), (2,5)] 5 :=
  combine node29 (move 2 node559)
private theorem node1467 : Cert [(0,3), (2,3), (2,3), (2,3), (2,5)] 6 :=
  ask [(0,3), (2,3), (2,3), (2,3), (2,5)] 2 2 node1465 node1466
private theorem node1468 : Cert [(0,3), (2,3), (2,3), (2,3), (2,5), (5,5)] 6 :=
  combine node1467 (move 5 (point 1))
private theorem node1469 : Cert [(0,3), (2,3), (2,3), (2,3), (2,5), (2,5)] 8 :=
  ask [(0,3), (2,3), (2,3), (2,3), (2,5), (2,5)] 5 4 node1468 node763
private theorem node1470 : Cert [(0,2), (5,6), (5,6), (5,6), (5,8), (5,8)] 8 :=
  combine node29 (move 5 node1456)
private theorem node1471 : Cert [(0,6), (5,6), (5,6), (5,6), (5,8), (5,8)] 9 :=
  ask [(0,6), (5,6), (5,6), (5,6), (5,8), (5,8)] 0 2 (move 3 node1469) node1470
private theorem node1472 : Cert [(0,8), (5,8), (5,8), (5,8), (5,8), (5,8)] 10 :=
  ask [(0,8), (5,8), (5,8), (5,8), (5,8), (5,8)] 3 6 node750 node1471
private theorem node1473 : Cert [(0,4), (4,4), (4,8), (4,8), (4,8), (4,8)] 10 :=
  combine node106 (move 4 node483)
private theorem node1474 : Cert [(0,8), (4,8), (4,8), (4,8), (4,8), (4,8)] 11 :=
  ask [(0,8), (4,8), (4,8), (4,8), (4,8), (4,8)] 1 4 node1472 node1473
private theorem node1475 : Cert [(0,3), (0,3), (4,8), (4,8), (4,8), (4,8)] 11 :=
  combine node79 (move 4 node483)
private theorem node1476 : Cert [(0,8), (0,8), (4,8), (4,8), (4,8), (4,8)] 12 :=
  ask [(0,8), (0,8), (4,8), (4,8), (4,8), (4,8)] 1 3 node1474 node1475
private theorem node1477 : Cert [(0,1), (1,9), (1,9), (5,9), (5,9), (5,9), (5,9)] 13 :=
  combine node4 (move 1 node1476)
private theorem node1478 : Cert [(0,9), (1,9), (1,9), (5,9), (5,9), (5,9), (5,9)] 14 :=
  ask [(0,9), (1,9), (1,9), (5,9), (5,9), (5,9), (5,9)] 0 1 (move 2 node1464) node1477
private theorem node1479 : Cert [(0,3), (5,13), (5,13), (9,13), (9,13), (9,13), (9,13)] 14 :=
  combine node43 (move 5 node1476)
private theorem node1480 : Cert [(0,13), (5,13), (5,13), (9,13), (9,13), (9,13), (9,13)] 15 :=
  ask [(0,13), (5,13), (5,13), (9,13), (9,13), (9,13), (9,13)] 0 3 (move 4 node1478) node1479
private theorem node1481 : Cert [(0,0), (0,13), (5,13), (5,13), (9,13), (9,13), (9,13), (9,13)] 15 :=
  combine (point 1) node1480
private theorem node1482 : Cert [(0,0), (0,5), (1,5)] 5 :=
  combine (point 1) node1275
private theorem node1483 : Cert [(0,5), (0,5), (1,5)] 7 :=
  ask [(0,5), (0,5), (1,5)] 0 0 (move 1 node233) node1482
private theorem node1484 : Cert [(0,0), (0,5), (0,5), (1,5)] 7 :=
  combine (point 1) node1483
private theorem node1485 : Cert [(0,5), (0,5), (0,5), (1,5)] 8 :=
  ask [(0,5), (0,5), (0,5), (1,5)] 0 0 (move 1 node483) node1484
private theorem node1486 : Cert [(0,0), (1,6), (1,6), (2,6)] 7 :=
  combine (point 1) (move 1 node1483)
private theorem node1487 : Cert [(0,6), (1,6), (1,6), (2,6)] 9 :=
  ask [(0,6), (1,6), (1,6), (2,6)] 0 0 (move 1 node1485) node1486
private theorem node1488 : Cert [(0,3), (5,10), (5,10), (6,10)] 9 :=
  combine node43 (move 5 node1483)
private theorem node1489 : Cert [(0,10), (5,10), (5,10), (6,10)] 10 :=
  ask [(0,10), (5,10), (5,10), (6,10)] 0 3 (move 4 node1487) node1488
private theorem node1490 : Cert [(0,10), (5,10), (5,10), (6,10), (10,10)] 10 :=
  combine node1489 (move 10 (point 1))
private theorem node1491 : Cert [(0,3), (5,8)] 4 :=
  combine node43 (move 5 node43)
private theorem node1492 : Cert [(0,8), (5,8)] 5 :=
  ask [(0,8), (5,8)] 0 3 (move 4 node198) node1491
private theorem node1493 : Cert [(0,8), (5,8), (8,8)] 5 :=
  combine node1492 (move 8 (point 1))
private theorem node1494 : Cert [(0,8), (5,8), (5,8)] 7 :=
  ask [(0,8), (5,8), (5,8)] 2 7 node1493 node615
private theorem node1495 : Cert [(0,8), (5,8), (5,8), (8,8)] 7 :=
  combine node1494 (move 8 (point 1))
private theorem node1496 : Cert [(0,7), (6,7), (7,7)] 4 :=
  combine node1289 (move 7 (point 1))
private theorem node1497 : Cert [(0,7), (6,7), (7,7), (7,7)] 4 :=
  combine node1496 (move 7 (point 1))
private theorem node1498 : Cert [(0,6), (6,6), (6,6)] 3 :=
  combine node281 (move 6 (point 1))
private theorem node1499 : Cert [(0,6), (6,6), (6,6), (6,7)] 4 :=
  combine node1498 (move 6 node4)
private theorem node1500 : Cert [(0,7), (6,7), (6,7), (6,7)] 5 :=
  ask [(0,7), (6,7), (6,7), (6,7)] 2 6 node1497 node1499
private theorem node1501 : Cert [(0,5), (5,5), (5,7), (6,7)] 6 :=
  combine node137 (move 5 node21)
private theorem node1502 : Cert [(0,7), (5,7), (5,7), (6,7)] 7 :=
  ask [(0,7), (5,7), (5,7), (6,7)] 1 5 node1500 node1501
private theorem node1503 : Cert [(0,8), (5,8), (5,8), (6,8)] 8 :=
  ask [(0,8), (5,8), (5,8), (6,8)] 3 7 node1495 node1502
private theorem node1504 : Cert [(0,9), (5,9), (5,9), (6,9)] 9 :=
  ask [(0,9), (5,9), (5,9), (6,9)] 3 8 node1348 node1503
private theorem node1505 : Cert [(0,9), (5,9), (5,9), (6,9), (9,9)] 9 :=
  combine node1504 (move 9 (point 1))
private theorem node1506 : Cert [(0,5), (5,5), (5,8), (6,8), (6,8)] 8 :=
  combine node137 (move 5 node330)
private theorem node1507 : Cert [(0,8), (5,8), (5,8), (6,8), (6,8)] 9 :=
  ask [(0,8), (5,8), (5,8), (6,8), (6,8)] 1 5 node1280 node1506
private theorem node1508 : Cert [(0,9), (5,9), (5,9), (6,9), (6,9)] 10 :=
  ask [(0,9), (5,9), (5,9), (6,9), (6,9)] 4 8 node1505 node1507
private theorem node1509 : Cert [(0,10), (5,10), (5,10), (6,10), (6,10)] 11 :=
  ask [(0,10), (5,10), (5,10), (6,10), (6,10)] 4 9 node1490 node1508
private theorem node1510 : Cert [(0,1), (0,1), (4,7), (5,7)] 6 :=
  combine node6 (move 4 node125)
private theorem node1511 : Cert [(0,1), (0,1), (0,3), (5,7)] 6 :=
  combine node562 (move 5 node29)
private theorem node1512 : Cert [(0,1), (0,1), (0,7), (5,7)] 7 :=
  ask [(0,1), (0,1), (0,7), (5,7)] 2 3 node1510 node1511
private theorem node1513 : Cert [(0,1), (0,1), (0,7), (5,7), (7,7)] 7 :=
  combine node1512 (move 7 (point 1))
private theorem node1514 : Cert [(0,1), (0,1), (3,6), (5,6), (5,6)] 6 :=
  combine node6 (move 3 node173)
private theorem node1515 : Cert [(0,1), (0,1), (0,2), (5,6), (5,6)] 5 :=
  combine node60 (move 5 node6)
private theorem node1516 : Cert [(0,1), (0,1), (0,6), (5,6), (5,6)] 7 :=
  ask [(0,1), (0,1), (0,6), (5,6), (5,6)] 2 2 node1514 node1515
private theorem node1517 : Cert [(0,1), (0,1), (0,7), (5,7), (5,7)] 8 :=
  ask [(0,1), (0,1), (0,7), (5,7), (5,7)] 4 6 node1513 node1516
private theorem node1518 : Cert [(0,2), (4,8), (6,8)] 6 :=
  combine node29 (move 4 node170)
private theorem node1519 : Cert [(0,2), (0,3), (6,8)] 6 :=
  combine node208 (move 6 node29)
private theorem node1520 : Cert [(0,2), (0,8), (6,8)] 7 :=
  ask [(0,2), (0,8), (6,8)] 1 3 node1518 node1519
private theorem node1521 : Cert [(0,2), (0,8), (6,8), (8,8)] 7 :=
  combine node1520 (move 8 (point 1))
private theorem node1522 : Cert [(0,2), (4,7), (6,7), (6,7)] 6 :=
  combine node29 (move 4 node173)
private theorem node1523 : Cert [(0,2), (0,3), (6,7), (6,7)] 6 :=
  combine node208 (move 6 node6)
private theorem node1524 : Cert [(0,2), (0,7), (6,7), (6,7)] 7 :=
  ask [(0,2), (0,7), (6,7), (6,7)] 1 3 node1522 node1523
private theorem node1525 : Cert [(0,2), (0,8), (6,8), (6,8)] 8 :=
  ask [(0,2), (0,8), (6,8), (6,8)] 3 7 node1521 node1524
private theorem node1526 : Cert [(0,0), (0,2), (0,8), (6,8), (6,8)] 8 :=
  combine (point 1) node1525
private theorem node1527 : Cert [(0,2), (0,2), (0,8), (6,8), (6,8)] 9 :=
  ask [(0,2), (0,2), (0,8), (6,8), (6,8)] 0 0 (move 1 node1517) node1526
private theorem node1528 : Cert [(0,1), (2,4), (2,10), (8,10), (8,10)] 9 :=
  combine node4 (move 2 node1525)
private theorem node1529 : Cert [(0,4), (2,4), (2,10), (8,10), (8,10)] 10 :=
  ask [(0,4), (2,4), (2,10), (8,10), (8,10)] 0 1 (move 2 node1527) node1528
private theorem node1530 : Cert [(0,1), (2,4), (2,7)] 6 :=
  combine node4 (move 2 node575)
private theorem node1531 : Cert [(0,4), (2,4), (2,7)] 7 :=
  ask [(0,4), (2,4), (2,7)] 0 1 (move 2 node937) node1530
private theorem node1532 : Cert [(0,4), (2,4), (2,7), (7,7), (7,10)] 9 :=
  combine node1531 (move 7 node78)
private theorem node1533 : Cert [(0,1), (2,4), (2,6)] 5 :=
  combine node4 (move 2 node578)
private theorem node1534 : Cert [(0,4), (2,4), (2,6)] 6 :=
  ask [(0,4), (2,4), (2,6)] 0 1 (move 2 node643) node1533
private theorem node1535 : Cert [(0,4), (2,4), (2,6), (6,6), (6,10)] 9 :=
  combine node1534 (move 6 node154)
private theorem node1536 : Cert [(0,4), (2,4), (2,7), (6,7), (6,10)] 10 :=
  ask [(0,4), (2,4), (2,7), (6,7), (6,10)] 3 6 node1532 node1535
private theorem node1537 : Cert [(0,4), (2,4), (2,10), (6,10), (6,10)] 11 :=
  ask [(0,4), (2,4), (2,10), (6,10), (6,10)] 3 7 node1529 node1536
private theorem node1538 : Cert [(0,10), (2,10), (2,10), (6,10), (6,10)] 12 :=
  ask [(0,10), (2,10), (2,10), (6,10), (6,10)] 1 4 node1509 node1537
private theorem node1539 : Cert [(0,0), (0,6), (2,6), (2,6)] 7 :=
  combine (point 1) node1300
private theorem node1540 : Cert [(0,6), (0,6), (2,6), (2,6)] 9 :=
  ask [(0,6), (0,6), (2,6), (2,6)] 0 0 (move 1 node1429) node1539
private theorem node1541 : Cert [(0,1), (4,8), (6,8), (6,8)] 6 :=
  combine node4 (move 4 node174)
private theorem node1542 : Cert [(0,1), (0,3), (6,8), (6,8)] 6 :=
  combine node557 (move 6 node31)
private theorem node1543 : Cert [(0,1), (0,8), (6,8), (6,8)] 7 :=
  ask [(0,1), (0,8), (6,8), (6,8)] 1 3 node1541 node1542
private theorem node1544 : Cert [(0,2), (2,2), (2,5)] 4 :=
  combine node29 (move 2 node78)
private theorem node1545 : Cert [(0,1), (1,1), (1,5)] 4 :=
  combine node4 (move 1 node154)
private theorem node1546 : Cert [(0,2), (1,2), (1,5)] 5 :=
  ask [(0,2), (1,2), (1,5)] 1 1 node1544 node1545
private theorem node1547 : Cert [(0,1), (3,5), (4,5), (4,8)] 6 :=
  combine node4 (move 3 node1546)
private theorem node1548 : Cert [(0,1), (0,2), (4,5), (4,8)] 7 :=
  combine node66 (move 4 node574)
private theorem node1549 : Cert [(0,1), (0,5), (4,5), (4,8)] 8 :=
  ask [(0,1), (0,5), (4,5), (4,8)] 1 2 node1547 node1548
private theorem node1550 : Cert [(0,1), (0,8), (4,8), (4,8)] 9 :=
  ask [(0,1), (0,8), (4,8), (4,8)] 2 5 node1543 node1549
private theorem node1551 : Cert [(0,8), (0,8), (4,8), (4,8)] 10 :=
  ask [(0,8), (0,8), (4,8), (4,8)] 0 1 (move 2 node1540) node1550
private theorem node1552 : Cert [(0,3), (6,14), (6,14), (10,14), (10,14)] 12 :=
  combine node43 (move 6 node1551)
private theorem node1553 : Cert [(0,14), (6,14), (6,14), (10,14), (10,14)] 13 :=
  ask [(0,14), (6,14), (6,14), (10,14), (10,14)] 0 3 (move 4 node1538) node1552
private theorem node1554 : Cert [(0,14), (6,14), (6,14), (10,14), (10,14), (14,14)] 13 :=
  combine node1553 (move 14 (point 1))
private theorem node1555 : Cert [(0,2), (0,2), (4,7), (4,7)] 7 :=
  combine node31 (move 4 node79)
private theorem node1556 : Cert [(0,2), (0,2), (0,3), (4,7)] 7 :=
  combine node210 (move 4 node43)
private theorem node1557 : Cert [(0,2), (0,2), (0,7), (4,7)] 8 :=
  ask [(0,2), (0,2), (0,7), (4,7)] 2 3 node1555 node1556
private theorem node1558 : Cert [(0,2), (0,3), (4,7)] 6 :=
  combine node208 (move 4 node43)
private theorem node1559 : Cert [(0,2), (0,7), (4,7)] 7 :=
  ask [(0,2), (0,7), (4,7)] 1 3 node450 node1558
private theorem node1560 : Cert [(0,1), (2,4), (2,9), (6,9)] 8 :=
  combine node4 (move 2 node1559)
private theorem node1561 : Cert [(0,4), (2,4), (2,9), (6,9)] 9 :=
  ask [(0,4), (2,4), (2,9), (6,9)] 0 1 (move 2 node1557) node1560
private theorem node1562 : Cert [(0,9), (2,9), (2,9), (6,9)] 10 :=
  ask [(0,9), (2,9), (2,9), (6,9)] 1 4 node1504 node1561
private theorem node1563 : Cert [(0,9), (2,9), (2,9), (6,9), (9,9)] 10 :=
  combine node1562 (move 9 (point 1))
private theorem node1564 : Cert [(0,3), (6,8), (7,8), (7,8), (7,8)] 6 :=
  combine node43 (move 6 node414)
private theorem node1565 : Cert [(0,8), (6,8), (7,8), (7,8), (7,8)] 7 :=
  ask [(0,8), (6,8), (7,8), (7,8), (7,8)] 0 3 (move 4 node463) node1564
private theorem node1566 : Cert [(0,5), (2,5), (7,8), (7,8), (7,8)] 7 :=
  combine node299 (move 7 node11)
private theorem node1567 : Cert [(0,8), (2,8), (7,8), (7,8), (7,8)] 8 :=
  ask [(0,8), (2,8), (7,8), (7,8), (7,8)] 1 5 node1565 node1566
private theorem node1568 : Cert [(0,6), (2,6)] 5 :=
  ask [(0,6), (2,6)] 1 4 node282 node170
private theorem node1569 : Cert [(0,6), (2,6), (6,6)] 5 :=
  combine node1568 (move 6 (point 1))
private theorem node1570 : Cert [(0,6), (2,6), (6,6), (6,8), (6,8)] 8 :=
  combine node1569 (move 6 node31)
private theorem node1571 : Cert [(0,8), (2,8), (6,8), (6,8), (6,8)] 9 :=
  ask [(0,8), (2,8), (6,8), (6,8), (6,8)] 2 6 node1567 node1570
private theorem node1572 : Cert [(0,5), (2,5), (2,5), (6,8), (6,8)] 9 :=
  combine node103 (move 6 node31)
private theorem node1573 : Cert [(0,8), (2,8), (2,8), (6,8), (6,8)] 10 :=
  ask [(0,8), (2,8), (2,8), (6,8), (6,8)] 2 5 node1571 node1572
private theorem node1574 : Cert [(0,9), (2,9), (2,9), (6,9), (6,9)] 11 :=
  ask [(0,9), (2,9), (2,9), (6,9), (6,9)] 4 8 node1563 node1573
private theorem node1575 : Cert [(0,9), (2,9), (2,9), (6,9), (6,9), (9,9)] 11 :=
  combine node1574 (move 9 (point 1))
private theorem node1576 : Cert [(0,3), (6,8)] 4 :=
  combine node43 (move 6 node29)
private theorem node1577 : Cert [(0,8), (6,8)] 5 :=
  ask [(0,8), (6,8)] 0 3 (move 4 node170) node1576
private theorem node1578 : Cert [(0,8), (6,8), (8,8)] 5 :=
  combine node1577 (move 8 (point 1))
private theorem node1579 : Cert [(0,3), (6,7), (6,7)] 4 :=
  combine node43 (move 6 node6)
private theorem node1580 : Cert [(0,7), (6,7), (6,7)] 5 :=
  ask [(0,7), (6,7), (6,7)] 0 3 (move 4 node173) node1579
private theorem node1581 : Cert [(0,8), (6,8), (6,8)] 6 :=
  ask [(0,8), (6,8), (6,8)] 2 7 node1578 node1580
private theorem node1582 : Cert [(0,5), (2,5), (6,8)] 7 :=
  combine node299 (move 6 node29)
private theorem node1583 : Cert [(0,8), (2,8), (6,8)] 8 :=
  ask [(0,8), (2,8), (6,8)] 1 5 node1581 node1582
private theorem node1584 : Cert [(0,8), (2,8), (6,8), (8,8)] 8 :=
  combine node1583 (move 8 (point 1))
private theorem node1585 : Cert [(0,4), (2,4), (6,7), (6,7)] 6 :=
  combine node170 (move 6 node6)
private theorem node1586 : Cert [(0,7), (2,7), (6,7), (6,7)] 7 :=
  ask [(0,7), (2,7), (6,7), (6,7)] 1 4 node919 node1585
private theorem node1587 : Cert [(0,8), (2,8), (6,8), (6,8)] 9 :=
  ask [(0,8), (2,8), (6,8), (6,8)] 3 7 node1584 node1586
private theorem node1588 : Cert [(0,8), (2,8), (6,8), (6,8), (8,8)] 9 :=
  combine node1587 (move 8 (point 1))
private theorem node1589 : Cert [(0,8), (2,8), (6,8), (6,8), (8,8), (8,8)] 9 :=
  combine node1588 (move 8 (point 1))
private theorem node1590 : Cert [(0,7), (2,7), (7,7)] 6 :=
  combine node1290 (move 7 (point 1))
private theorem node1591 : Cert [(0,7), (2,7), (6,7)] 7 :=
  ask [(0,7), (2,7), (6,7)] 2 6 node1590 node1569
private theorem node1592 : Cert [(0,7), (2,7), (6,7), (7,7)] 7 :=
  combine node1591 (move 7 (point 1))
private theorem node1593 : Cert [(0,7), (2,7), (6,7), (7,7), (7,7)] 7 :=
  combine node1592 (move 7 (point 1))
private theorem node1594 : Cert [(0,7), (2,7), (6,7), (7,7), (7,7), (7,8)] 8 :=
  combine node1593 (move 7 node4)
private theorem node1595 : Cert [(0,6), (2,6), (6,6), (6,6)] 5 :=
  combine node1569 (move 6 (point 1))
private theorem node1596 : Cert [(0,6), (2,6), (6,6), (6,6), (6,7), (6,8)] 8 :=
  combine node1595 (move 6 node66)
private theorem node1597 : Cert [(0,7), (2,7), (6,7), (6,7), (6,7), (6,8)] 9 :=
  ask [(0,7), (2,7), (6,7), (6,7), (6,7), (6,8)] 3 6 node1594 node1596
private theorem node1598 : Cert [(0,8), (2,8), (6,8), (6,8), (6,8), (6,8)] 10 :=
  ask [(0,8), (2,8), (6,8), (6,8), (6,8), (6,8)] 4 7 node1589 node1597
private theorem node1599 : Cert [(0,5), (2,5), (2,5), (6,8), (6,8), (6,8)] 10 :=
  combine node103 (move 6 node33)
private theorem node1600 : Cert [(0,8), (2,8), (2,8), (6,8), (6,8), (6,8)] 11 :=
  ask [(0,8), (2,8), (2,8), (6,8), (6,8), (6,8)] 2 5 node1598 node1599
private theorem node1601 : Cert [(0,9), (2,9), (2,9), (6,9), (6,9), (6,9)] 12 :=
  ask [(0,9), (2,9), (2,9), (6,9), (6,9), (6,9)] 5 8 node1575 node1600
private theorem node1602 : Cert [(0,3), (6,13), (6,13), (10,13), (10,13), (10,13)] 12 :=
  combine node43 (move 6 node186)
private theorem node1603 : Cert [(0,13), (6,13), (6,13), (10,13), (10,13), (10,13)] 13 :=
  ask [(0,13), (6,13), (6,13), (10,13), (10,13), (10,13)] 0 3 (move 4 node1601) node1602
private theorem node1604 : Cert [(0,14), (6,14), (6,14), (10,14), (10,14), (10,14)] 14 :=
  ask [(0,14), (6,14), (6,14), (10,14), (10,14), (10,14)] 5 13 node1554 node1603
private theorem node1605 : Cert [(0,14), (6,14), (6,14), (10,14), (10,14), (10,14), (14,14)] 14 :=
  combine node1604 (move 14 (point 1))
private theorem node1606 : Cert [(0,2), (3,7), (6,7), (6,7), (6,7)] 7 :=
  combine node29 (move 3 node112)
private theorem node1607 : Cert [(0,7), (3,7), (6,7), (6,7), (6,7)] 8 :=
  ask [(0,7), (3,7), (6,7), (6,7), (6,7)] 0 2 (move 3 node708) node1606
private theorem node1608 : Cert [(0,5), (9,13), (12,13), (12,13), (12,13)] 8 :=
  combine node136 (move 9 node112)
private theorem node1609 : Cert [(0,13), (9,13), (12,13), (12,13), (12,13)] 9 :=
  ask [(0,13), (9,13), (12,13), (12,13), (12,13)] 0 5 (move 6 node1607) node1608
private theorem node1610 : Cert [(0,11), (9,11), (11,11), (11,13), (11,13)] 9 :=
  combine node1306 (move 11 node31)
private theorem node1611 : Cert [(0,13), (9,13), (11,13), (11,13), (11,13)] 10 :=
  ask [(0,13), (9,13), (11,13), (11,13), (11,13)] 2 11 node1609 node1610
private theorem node1612 : Cert [(0,13), (9,13), (11,13), (11,13), (11,13), (13,13)] 10 :=
  combine node1611 (move 13 (point 1))
private theorem node1613 : Cert [(0,13), (9,13), (11,13), (11,13), (11,13), (13,13), (13,13)] 10 :=
  combine node1612 (move 13 (point 1))
private theorem node1614 : Cert [(0,4), (3,4), (5,6)] 5 :=
  combine node107 (move 5 node4)
private theorem node1615 : Cert [(0,6), (3,6), (5,6)] 6 :=
  ask [(0,6), (3,6), (5,6)] 1 4 node227 node1614
private theorem node1616 : Cert [(0,6), (3,6), (5,6), (6,6)] 6 :=
  combine node1615 (move 6 (point 1))
private theorem node1617 : Cert [(0,6), (3,6), (5,6), (6,6), (6,6)] 6 :=
  combine node1616 (move 6 (point 1))
private theorem node1618 : Cert [(0,6), (3,6), (5,6), (6,6), (6,6), (6,6)] 6 :=
  combine node1617 (move 6 (point 1))
private theorem node1619 : Cert [(0,5), (3,5), (5,5), (5,5)] 5 :=
  combine node590 (move 5 (point 1))
private theorem node1620 : Cert [(0,5), (3,5), (5,5), (5,5), (5,6), (5,6)] 7 :=
  combine node1619 (move 5 node6)
private theorem node1621 : Cert [(0,6), (3,6), (5,6), (5,6), (5,6), (5,6)] 8 :=
  ask [(0,6), (3,6), (5,6), (5,6), (5,6), (5,6)] 3 5 node1618 node1620
private theorem node1622 : Cert [(0,6), (3,6), (5,6), (5,6), (5,6), (5,6), (7,7)] 8 :=
  combine node1621 (move 7 (point 1))
private theorem node1623 : Cert [(0,4), (3,4), (5,6), (5,6)] 6 :=
  combine node107 (move 5 node6)
private theorem node1624 : Cert [(0,6), (3,6), (5,6), (5,6)] 7 :=
  ask [(0,6), (3,6), (5,6), (5,6)] 1 4 node394 node1623
private theorem node1625 : Cert [(0,6), (3,6), (5,6), (5,6), (6,6)] 7 :=
  combine node1624 (move 6 (point 1))
private theorem node1626 : Cert [(0,6), (3,6), (5,6), (5,6), (6,6), (6,6)] 7 :=
  combine node1625 (move 6 (point 1))
private theorem node1627 : Cert [(0,6), (3,6), (5,6), (5,6), (6,6), (6,6), (6,6)] 7 :=
  combine node1626 (move 6 (point 1))
private theorem node1628 : Cert [(0,5), (3,5), (5,5), (5,5), (5,5)] 5 :=
  combine node1619 (move 5 (point 1))
private theorem node1629 : Cert [(0,5), (3,5), (5,5), (5,5), (5,5), (5,6), (5,6)] 7 :=
  combine node1628 (move 5 node6)
private theorem node1630 : Cert [(0,6), (3,6), (5,6), (5,6), (5,6), (5,6), (5,6)] 8 :=
  ask [(0,6), (3,6), (5,6), (5,6), (5,6), (5,6), (5,6)] 4 5 node1627 node1629
private theorem node1631 : Cert [(0,6), (3,6), (5,6), (5,6), (5,6), (5,6), (5,7)] 9 :=
  ask [(0,6), (3,6), (5,6), (5,6), (5,6), (5,6), (5,7)] 6 6 node1622 node1630
private theorem node1632 : Cert [(0,5), (9,12), (11,12), (11,12), (11,12), (11,12), (11,13)] 9 :=
  combine node136 (move 9 node1122)
private theorem node1633 : Cert [(0,12), (9,12), (11,12), (11,12), (11,12), (11,12), (11,13)] 10 :=
  ask [(0,12), (9,12), (11,12), (11,12), (11,12), (11,12), (11,13)] 0 5 (move 6 node1631) node1632
private theorem node1634 : Cert [(0,13), (9,13), (11,13), (11,13), (11,13), (11,13), (11,13)] 11 :=
  ask [(0,13), (9,13), (11,13), (11,13), (11,13), (11,13), (11,13)] 5 12 node1613 node1633
private theorem node1635 : Cert [(0,10)] 4 :=
  ask [(0,10)] 0 4 (move 5 node136) node105
private theorem node1636 : Cert [(0,10), (10,10)] 4 :=
  combine node1635 (move 10 (point 1))
private theorem node1637 : Cert [(0,9)] 4 :=
  ask [(0,9)] 0 4 (move 5 node105) node105
private theorem node1638 : Cert [(0,9), (9,9)] 4 :=
  combine node1637 (move 9 (point 1))
private theorem node1639 : Cert [(0,10), (9,10)] 5 :=
  ask [(0,10), (9,10)] 1 9 node1636 node1638
private theorem node1640 : Cert [(0,10), (9,10), (10,10)] 5 :=
  combine node1639 (move 10 (point 1))
private theorem node1641 : Cert [(0,10), (9,10), (10,10), (10,13), (10,13), (10,13), (10,13)] 11 :=
  combine node1640 (move 10 node83)
private theorem node1642 : Cert [(0,13), (9,13), (10,13), (10,13), (10,13), (10,13), (10,13)] 12 :=
  ask [(0,13), (9,13), (10,13), (10,13), (10,13), (10,13), (10,13)] 2 10 node1634 node1641
private theorem node1643 : Cert [(0,8), (6,8), (10,13), (10,13), (10,13), (10,13), (10,13)] 12 :=
  combine node1577 (move 10 node91)
private theorem node1644 : Cert [(0,13), (6,13), (10,13), (10,13), (10,13), (10,13), (10,13)] 13 :=
  ask [(0,13), (6,13), (10,13), (10,13), (10,13), (10,13), (10,13)] 1 8 node1642 node1643
private theorem node1645 : Cert [(0,3), (6,9), (6,9)] 6 :=
  combine node43 (move 6 node79)
private theorem node1646 : Cert [(0,9), (6,9), (6,9)] 7 :=
  ask [(0,9), (6,9), (6,9)] 0 3 (move 4 node103) node1645
private theorem node1647 : Cert [(0,9), (6,9), (6,9), (10,13), (10,13), (10,13), (10,13)] 13 :=
  combine node1646 (move 10 node83)
private theorem node1648 : Cert [(0,13), (6,13), (6,13), (10,13), (10,13), (10,13), (10,13)] 14 :=
  ask [(0,13), (6,13), (6,13), (10,13), (10,13), (10,13), (10,13)] 2 9 node1644 node1647
private theorem node1649 : Cert [(0,14), (6,14), (6,14), (10,14), (10,14), (10,14), (10,14)] 15 :=
  ask [(0,14), (6,14), (6,14), (10,14), (10,14), (10,14), (10,14)] 6 13 node1605 node1648
private theorem node1650 : Cert [(0,0), (0,14), (6,14), (6,14), (10,14), (10,14), (10,14), (10,14)] 15 :=
  combine (point 1) node1649
private theorem node1651 : Cert [(0,1), (0,14), (6,14), (6,14), (10,14), (10,14), (10,14), (10,14)] 16 :=
  ask [(0,1), (0,14), (6,14), (6,14), (10,14), (10,14), (10,14), (10,14)] 0 0 (move 1 node1481) node1650
private theorem node1652 : Cert [(0,3), (0,3), (6,12), (8,12), (8,12), (8,12)] 12 :=
  combine node79 (move 6 node1419)
private theorem node1653 : Cert [(0,3), (0,3), (0,5), (8,12), (8,12), (8,12)] 12 :=
  combine node427 (move 8 node233)
private theorem node1654 : Cert [(0,3), (0,3), (0,12), (8,12), (8,12), (8,12)] 13 :=
  ask [(0,3), (0,3), (0,12), (8,12), (8,12), (8,12)] 2 5 node1652 node1653
private theorem node1655 : Cert [(0,1), (2,5), (2,5), (2,14), (10,14), (10,14), (10,14)] 14 :=
  combine node4 (move 2 node1654)
private theorem node1656 : Cert [(0,2), (5,11), (7,11), (7,11), (7,11)] 10 :=
  combine node29 (move 5 node1419)
private theorem node1657 : Cert [(0,2), (0,4), (7,11), (7,11), (7,11)] 10 :=
  combine node578 (move 7 node233)
private theorem node1658 : Cert [(0,2), (0,11), (7,11), (7,11), (7,11)] 11 :=
  ask [(0,2), (0,11), (7,11), (7,11), (7,11)] 1 4 node1656 node1657
private theorem node1659 : Cert [(0,1), (0,1), (3,5), (3,14), (10,14), (10,14), (10,14)] 13 :=
  combine node6 (move 3 node1658)
private theorem node1660 : Cert [(0,7), (3,7), (3,7), (3,7)] 9 :=
  ask [(0,7), (3,7), (3,7), (3,7)] 3 6 node800 node594
private theorem node1661 : Cert [(0,1), (0,1), (0,2), (7,14), (10,14), (10,14), (10,14)] 12 :=
  combine node60 (move 7 node1660)
private theorem node1662 : Cert [(0,1), (0,1), (0,2), (4,6)] 5 :=
  combine node60 (move 4 node29)
private theorem node1663 : Cert [(0,1), (1,1), (1,2), (1,3)] 4 :=
  combine node4 (move 1 node67)
private theorem node1664 : Cert [(0,0), (0,0), (0,2), (0,3)] 4 :=
  combine (point 1) node209
private theorem node1665 : Cert [(0,1), (0,1), (0,2), (0,3)] 5 :=
  ask [(0,1), (0,1), (0,2), (0,3)] 1 0 node1663 node1664
private theorem node1666 : Cert [(0,1), (0,1), (0,2), (0,6)] 6 :=
  ask [(0,1), (0,1), (0,2), (0,6)] 3 3 node1662 node1665
private theorem node1667 : Cert [(0,1), (0,1), (0,2), (0,6), (10,14), (10,14), (10,14)] 12 :=
  combine node1666 (move 10 node233)
private theorem node1668 : Cert [(0,1), (0,1), (0,2), (0,14), (10,14), (10,14), (10,14)] 13 :=
  ask [(0,1), (0,1), (0,2), (0,14), (10,14), (10,14), (10,14)] 3 6 node1661 node1667
private theorem node1669 : Cert [(0,1), (0,1), (0,5), (0,14), (10,14), (10,14), (10,14)] 14 :=
  ask [(0,1), (0,1), (0,5), (0,14), (10,14), (10,14), (10,14)] 2 2 node1659 node1668
private theorem node1670 : Cert [(0,1), (0,5), (0,5), (0,14), (10,14), (10,14), (10,14)] 15 :=
  ask [(0,1), (0,5), (0,5), (0,14), (10,14), (10,14), (10,14)] 1 1 node1655 node1669
private theorem node1671 : Cert [(0,1), (0,5), (0,5), (0,14), (10,14), (10,14), (10,14), (14,14)] 15 :=
  combine node1670 (move 14 (point 1))
private theorem node1672 : Cert [(0,3), (0,3), (6,11), (9,11), (9,11), (9,11), (9,11)] 11 :=
  combine node79 (move 6 node786)
private theorem node1673 : Cert [(0,3), (0,3), (0,5), (9,11), (9,11), (9,11), (9,11)] 11 :=
  combine node427 (move 9 node77)
private theorem node1674 : Cert [(0,3), (0,3), (0,11), (9,11), (9,11), (9,11), (9,11)] 12 :=
  ask [(0,3), (0,3), (0,11), (9,11), (9,11), (9,11), (9,11)] 2 5 node1672 node1673
private theorem node1675 : Cert [(0,3), (0,8)] 5 :=
  ask [(0,3), (0,8)] 1 4 node1491 node832
private theorem node1676 : Cert [(0,0), (0,3), (0,8)] 5 :=
  combine (point 1) node1675
private theorem node1677 : Cert [(0,3), (0,3), (0,8)] 7 :=
  ask [(0,3), (0,3), (0,8)] 0 0 (move 1 node696) node1676
private theorem node1678 : Cert [(0,3), (0,3), (0,8), (8,8)] 7 :=
  combine node1677 (move 8 (point 1))
private theorem node1679 : Cert [(0,3), (0,3), (0,8), (8,8), (8,11), (8,11), (8,11)] 12 :=
  combine node1678 (move 8 node81)
private theorem node1680 : Cert [(0,3), (0,3), (0,11), (8,11), (8,11), (8,11), (8,11)] 13 :=
  ask [(0,3), (0,3), (0,11), (8,11), (8,11), (8,11), (8,11)] 3 8 node1674 node1679
private theorem node1681 : Cert [(0,1), (2,5), (2,5), (2,13), (10,13), (10,13), (10,13), (10,13)] 14 :=
  combine node4 (move 2 node1680)
private theorem node1682 : Cert [(0,2), (5,10), (7,10), (7,10), (7,10), (7,10)] 10 :=
  combine node29 (move 5 node788)
private theorem node1683 : Cert [(0,2), (0,4), (7,10), (7,10), (7,10), (7,10)] 10 :=
  combine node578 (move 7 node83)
private theorem node1684 : Cert [(0,2), (0,10), (7,10), (7,10), (7,10), (7,10)] 11 :=
  ask [(0,2), (0,10), (7,10), (7,10), (7,10), (7,10)] 1 4 node1682 node1683
private theorem node1685 : Cert [(0,1), (0,1), (3,5), (3,13), (10,13), (10,13), (10,13), (10,13)] 13 :=
  combine node6 (move 3 node1684)
private theorem node1686 : Cert [(0,2), (4,6), (4,6), (4,6), (4,6)] 7 :=
  combine node29 (move 4 node77)
private theorem node1687 : Cert [(0,6), (4,6), (4,6), (4,6), (4,6)] 8 :=
  ask [(0,6), (4,6), (4,6), (4,6), (4,6)] 0 2 (move 3 node336) node1686
private theorem node1688 : Cert [(0,1), (0,1), (0,2), (7,13), (11,13), (11,13), (11,13), (11,13)] 11 :=
  combine node60 (move 7 node1687)
private theorem node1689 : Cert [(0,1), (0,1), (0,2), (0,6), (11,13), (11,13), (11,13), (11,13)] 11 :=
  combine node1666 (move 11 node77)
private theorem node1690 : Cert [(0,1), (0,1), (0,2), (0,13), (11,13), (11,13), (11,13), (11,13)] 12 :=
  ask [(0,1), (0,1), (0,2), (0,13), (11,13), (11,13), (11,13), (11,13)] 3 6 node1688 node1689
private theorem node1691 : Cert [(0,1), (0,1), (0,2), (6,10)] 6 :=
  combine node60 (move 6 node105)
private theorem node1692 : Cert [(0,1), (0,1), (0,2), (0,10)] 7 :=
  ask [(0,1), (0,1), (0,2), (0,10)] 3 5 node1691 node1399
private theorem node1693 : Cert [(0,1), (0,1), (0,2), (0,10), (10,10), (10,13), (10,13), (10,13)] 12 :=
  combine node1692 (move 10 node82)
private theorem node1694 : Cert [(0,1), (0,1), (0,2), (0,13), (10,13), (10,13), (10,13), (10,13)] 13 :=
  ask [(0,1), (0,1), (0,2), (0,13), (10,13), (10,13), (10,13), (10,13)] 4 10 node1690 node1693
private theorem node1695 : Cert [(0,1), (0,1), (0,5), (0,13), (10,13), (10,13), (10,13), (10,13)] 14 :=
  ask [(0,1), (0,1), (0,5), (0,13), (10,13), (10,13), (10,13), (10,13)] 2 2 node1685 node1694
private theorem node1696 : Cert [(0,1), (0,5), (0,5), (0,13), (10,13), (10,13), (10,13), (10,13)] 15 :=
  ask [(0,1), (0,5), (0,5), (0,13), (10,13), (10,13), (10,13), (10,13)] 1 1 node1681 node1695
private theorem node1697 : Cert [(0,1), (0,5), (0,5), (0,14), (10,14), (10,14), (10,14), (10,14)] 16 :=
  ask [(0,1), (0,5), (0,5), (0,14), (10,14), (10,14), (10,14), (10,14)] 7 13 node1671 node1696
private theorem node1698 : Cert [(0,1), (0,14), (0,14), (0,14), (10,14), (10,14), (10,14), (10,14)] 17 :=
  ask [(0,1), (0,14), (0,14), (0,14), (10,14), (10,14), (10,14), (10,14)] 2 5 node1651 node1697
private theorem node1699 : Cert [(0,1), (0,15), (0,15), (0,15), (10,15), (10,15), (10,15), (10,15)] 18 :=
  ask [(0,1), (0,15), (0,15), (0,15), (10,15), (10,15), (10,15), (10,15)] 7 14 node1406 node1698
private theorem node1700 : Cert [(0,1), (0,15), (0,15), (0,15), (10,15), (10,15), (10,15), (10,15), (15,15)] 18 :=
  combine node1699 (move 15 (point 1))
private theorem node1701 : Cert [(0,7), (0,7), (0,7), (6,7), (6,7), (7,7)] 9 :=
  combine node924 (move 7 (point 1))
private theorem node1702 : Cert [(0,7), (0,7), (0,7), (6,7), (6,7), (7,7), (7,7)] 9 :=
  combine node1701 (move 7 (point 1))
private theorem node1703 : Cert [(0,7), (0,7), (0,7), (6,7), (6,7), (7,7), (7,7), (7,7)] 9 :=
  combine node1702 (move 7 (point 1))
private theorem node1704 : Cert [(0,6), (0,6), (0,6), (6,6), (6,6), (6,6)] 7 :=
  combine node947 (move 6 (point 1))
private theorem node1705 : Cert [(0,6), (0,6), (0,6), (6,6), (6,6), (6,6), (6,7), (6,7)] 9 :=
  combine node1704 (move 6 node6)
private theorem node1706 : Cert [(0,7), (0,7), (0,7), (6,7), (6,7), (6,7), (6,7), (6,7)] 10 :=
  ask [(0,7), (0,7), (0,7), (6,7), (6,7), (6,7), (6,7), (6,7)] 5 6 node1703 node1705
private theorem node1707 : Cert [(0,0), (0,3), (1,3)] 4 :=
  combine (point 1) node125
private theorem node1708 : Cert [(0,3), (0,3), (1,3)] 5 :=
  ask [(0,3), (0,3), (1,3)] 0 0 (move 1 node33) node1707
private theorem node1709 : Cert [(0,0), (0,3), (0,3), (1,3)] 5 :=
  combine (point 1) node1708
private theorem node1710 : Cert [(0,3), (0,3), (0,3), (1,3)] 6 :=
  ask [(0,3), (0,3), (0,3), (1,3)] 0 0 (move 1 node77) node1709
private theorem node1711 : Cert [(0,0), (0,4), (2,4)] 4 :=
  combine (point 1) node170
private theorem node1712 : Cert [(0,4), (0,4), (2,4)] 6 :=
  ask [(0,4), (0,4), (2,4)] 0 0 (move 1 node1708) node1711
private theorem node1713 : Cert [(0,0), (0,4), (0,4), (2,4)] 6 :=
  combine (point 1) node1712
private theorem node1714 : Cert [(0,4), (0,4), (0,4), (2,4)] 7 :=
  ask [(0,4), (0,4), (0,4), (2,4)] 0 0 (move 1 node1710) node1713
private theorem node1715 : Cert [(0,5), (0,5), (3,5)] 6 :=
  ask [(0,5), (0,5), (3,5)] 2 4 node469 node874
private theorem node1716 : Cert [(0,0), (0,5), (0,5), (3,5)] 6 :=
  combine (point 1) node1715
private theorem node1717 : Cert [(0,5), (0,5), (0,5), (3,5)] 8 :=
  ask [(0,5), (0,5), (0,5), (3,5)] 0 0 (move 1 node1714) node1716
private theorem node1718 : Cert [(0,5), (0,5), (0,5), (3,5), (6,7), (6,7), (6,7), (6,7)] 11 :=
  combine node1717 (move 6 node76)
private theorem node1719 : Cert [(0,7), (0,7), (0,7), (3,7), (6,7), (6,7), (6,7), (6,7)] 12 :=
  ask [(0,7), (0,7), (0,7), (3,7), (6,7), (6,7), (6,7), (6,7)] 3 5 node1706 node1718
private theorem node1720 : Cert [(0,5), (0,5), (0,5), (3,5), (5,5)] 8 :=
  combine node1717 (move 5 (point 1))
private theorem node1721 : Cert [(0,5), (0,5), (0,5), (3,5), (5,5), (5,7), (5,7), (5,7)] 12 :=
  combine node1720 (move 5 node33)
private theorem node1722 : Cert [(0,7), (0,7), (0,7), (3,7), (5,7), (5,7), (5,7), (5,7)] 13 :=
  ask [(0,7), (0,7), (0,7), (3,7), (5,7), (5,7), (5,7), (5,7)] 4 5 node1719 node1721
private theorem node1723 : Cert [(0,6), (3,6), (3,6), (4,6), (4,6), (6,6)] 8 :=
  combine node376 (move 6 (point 1))
private theorem node1724 : Cert [(0,6), (3,6), (3,6), (4,6), (4,6), (6,6), (6,6)] 8 :=
  combine node1723 (move 6 (point 1))
private theorem node1725 : Cert [(0,3), (3,3), (3,5), (4,5), (4,5), (4,5)] 6 :=
  combine node44 (move 3 node414)
private theorem node1726 : Cert [(0,5), (3,5), (3,5), (4,5), (4,5), (4,5)] 7 :=
  ask [(0,5), (3,5), (3,5), (4,5), (4,5), (4,5)] 1 3 node408 node1725
private theorem node1727 : Cert [(0,5), (3,5), (3,5), (4,5), (4,5), (4,5), (6,6)] 7 :=
  combine node1726 (move 6 (point 1))
private theorem node1728 : Cert [(0,5), (3,5), (3,5), (4,5), (5,5)] 6 :=
  combine node802 (move 5 (point 1))
private theorem node1729 : Cert [(0,5), (3,5), (3,5), (4,5), (5,5), (5,5)] 6 :=
  combine node1728 (move 5 (point 1))
private theorem node1730 : Cert [(0,5), (3,5), (3,5), (4,5), (5,5), (5,5), (5,5)] 6 :=
  combine node1729 (move 5 (point 1))
private theorem node1731 : Cert [(0,4), (3,4), (3,4), (4,4), (4,4), (4,5), (4,5)] 6 :=
  combine node320 (move 4 node6)
private theorem node1732 : Cert [(0,5), (3,5), (3,5), (4,5), (4,5), (4,5), (4,5)] 7 :=
  ask [(0,5), (3,5), (3,5), (4,5), (4,5), (4,5), (4,5)] 4 4 node1730 node1731
private theorem node1733 : Cert [(0,5), (3,5), (3,5), (4,5), (4,5), (4,5), (4,6)] 8 :=
  ask [(0,5), (3,5), (3,5), (4,5), (4,5), (4,5), (4,6)] 6 5 node1727 node1732
private theorem node1734 : Cert [(0,6), (3,6), (3,6), (4,6), (4,6), (4,6), (4,6)] 9 :=
  ask [(0,6), (3,6), (3,6), (4,6), (4,6), (4,6), (4,6)] 5 5 node1724 node1733
private theorem node1735 : Cert [(0,2), (0,2), (2,6), (4,6), (4,6), (4,6), (4,6)] 10 :=
  combine node31 (move 2 node180)
private theorem node1736 : Cert [(0,6), (0,6), (2,6), (4,6), (4,6), (4,6), (4,6)] 11 :=
  ask [(0,6), (0,6), (2,6), (4,6), (4,6), (4,6), (4,6)] 1 2 node1734 node1735
private theorem node1737 : Cert [(0,4), (2,4), (2,4), (2,4), (4,4)] 6 :=
  combine node114 (move 4 (point 1))
private theorem node1738 : Cert [(0,4), (2,4), (2,4), (2,4), (4,4), (4,4)] 6 :=
  combine node1737 (move 4 (point 1))
private theorem node1739 : Cert [(0,4), (2,4), (2,4), (2,4), (2,4), (2,4)] 7 :=
  ask [(0,4), (2,4), (2,4), (2,4), (2,4), (2,4)] 4 3 node1738 node1122
private theorem node1740 : Cert [(0,1), (4,8), (6,8), (6,8), (6,8), (6,8), (6,8)] 8 :=
  combine node4 (move 4 node1739)
private theorem node1741 : Cert [(0,1), (0,3), (6,8), (6,8), (6,8), (6,8), (6,8)] 8 :=
  combine node557 (move 6 node36)
private theorem node1742 : Cert [(0,1), (0,8), (6,8), (6,8), (6,8), (6,8), (6,8)] 9 :=
  ask [(0,1), (0,8), (6,8), (6,8), (6,8), (6,8), (6,8)] 1 3 node1740 node1741
private theorem node1743 : Cert [(0,1), (3,5), (4,5)] 4 :=
  combine node4 (move 3 node21)
private theorem node1744 : Cert [(0,1), (0,5), (4,5)] 5 :=
  ask [(0,1), (0,5), (4,5)] 1 2 node1743 node856
private theorem node1745 : Cert [(0,1), (0,5), (4,5), (6,8), (6,8), (6,8), (6,8)] 10 :=
  combine node1744 (move 6 node77)
private theorem node1746 : Cert [(0,1), (0,8), (4,8), (6,8), (6,8), (6,8), (6,8)] 11 :=
  ask [(0,1), (0,8), (4,8), (6,8), (6,8), (6,8), (6,8)] 2 5 node1742 node1745
private theorem node1747 : Cert [(0,8), (0,8), (4,8), (6,8), (6,8), (6,8), (6,8)] 12 :=
  ask [(0,8), (0,8), (4,8), (6,8), (6,8), (6,8), (6,8)] 0 1 (move 2 node1736) node1746
private theorem node1748 : Cert [(0,1), (1,9), (1,9), (5,9), (7,9), (7,9), (7,9), (7,9)] 13 :=
  combine node4 (move 1 node1747)
private theorem node1749 : Cert [(0,9), (1,9), (1,9), (5,9), (7,9), (7,9), (7,9), (7,9)] 14 :=
  ask [(0,9), (1,9), (1,9), (5,9), (7,9), (7,9), (7,9), (7,9)] 0 1 (move 2 node1722) node1748
private theorem node1750 : Cert [(0,3), (5,13), (5,13), (9,13), (11,13), (11,13), (11,13), (11,13)] 14 :=
  combine node43 (move 5 node1747)
private theorem node1751 : Cert [(0,13), (5,13), (5,13), (9,13), (11,13), (11,13), (11,13), (11,13)] 15 :=
  ask [(0,13), (5,13), (5,13), (9,13), (11,13), (11,13), (11,13), (11,13)] 0 3 (move 4 node1749) node1750
private theorem node1752 : Cert [(0,0), (0,13), (5,13), (5,13), (9,13), (11,13), (11,13), (11,13), (11,13)] 15 :=
  combine (point 1) node1751
private theorem node1753 : Cert [(0,0), (0,4), (1,4), (1,4), (3,4)] 7 :=
  combine (point 1) node729
private theorem node1754 : Cert [(0,4), (0,4), (1,4), (1,4), (3,4)] 8 :=
  ask [(0,4), (0,4), (1,4), (1,4), (3,4)] 0 0 (move 1 node967) node1753
private theorem node1755 : Cert [(0,0), (0,5), (2,5), (2,5), (4,5)] 7 :=
  combine (point 1) node608
private theorem node1756 : Cert [(0,5), (0,5), (2,5), (2,5), (4,5)] 9 :=
  ask [(0,5), (0,5), (2,5), (2,5), (4,5)] 0 0 (move 1 node1754) node1755
private theorem node1757 : Cert [(0,0), (0,6), (3,6), (3,6), (5,6)] 8 :=
  combine (point 1) node1047
private theorem node1758 : Cert [(0,6), (0,6), (3,6), (3,6), (5,6)] 10 :=
  ask [(0,6), (0,6), (3,6), (3,6), (5,6)] 0 0 (move 1 node1756) node1757
private theorem node1759 : Cert [(0,2), (5,9), (6,9), (6,9), (8,9)] 9 :=
  combine node29 (move 5 node729)
private theorem node1760 : Cert [(0,2), (1,4)] 4 :=
  ask [(0,2), (1,4)] 1 2 node577 node21
private theorem node1761 : Cert [(0,2), (1,4), (6,9), (6,9), (8,9)] 9 :=
  combine node1760 (move 6 node604)
private theorem node1762 : Cert [(0,2), (1,9), (6,9), (6,9), (8,9)] 10 :=
  ask [(0,2), (1,9), (6,9), (6,9), (8,9)] 1 4 node1759 node1761
private theorem node1763 : Cert [(0,9), (1,9), (6,9), (6,9), (8,9)] 11 :=
  ask [(0,9), (1,9), (6,9), (6,9), (8,9)] 0 2 (move 3 node1758) node1762
private theorem node1764 : Cert [(0,9), (1,9), (6,9), (6,9), (8,9), (9,9)] 11 :=
  combine node1763 (move 9 (point 1))
private theorem node1765 : Cert [(0,9), (1,9), (6,9), (6,9), (8,9), (9,9), (9,9)] 11 :=
  combine node1764 (move 9 (point 1))
private theorem node1766 : Cert [(0,9), (1,9), (6,9), (6,9), (8,9), (9,9), (9,9), (9,9)] 11 :=
  combine node1765 (move 9 (point 1))
private theorem node1767 : Cert [(0,5), (1,5), (6,8)] 7 :=
  combine node1275 (move 6 node29)
private theorem node1768 : Cert [(0,8), (1,8), (6,8)] 8 :=
  ask [(0,8), (1,8), (6,8)] 1 5 node1581 node1767
private theorem node1769 : Cert [(0,8), (1,8), (6,8), (8,8)] 8 :=
  combine node1768 (move 8 (point 1))
private theorem node1770 : Cert [(0,4), (1,4), (6,7), (6,7)] 6 :=
  combine node198 (move 6 node6)
private theorem node1771 : Cert [(0,7), (1,7), (6,7), (6,7)] 7 :=
  ask [(0,7), (1,7), (6,7), (6,7)] 1 4 node919 node1770
private theorem node1772 : Cert [(0,8), (1,8), (6,8), (6,8)] 9 :=
  ask [(0,8), (1,8), (6,8), (6,8)] 3 7 node1769 node1771
private theorem node1773 : Cert [(0,8), (1,8), (6,8), (6,8), (8,8)] 9 :=
  combine node1772 (move 8 (point 1))
private theorem node1774 : Cert [(0,8), (1,8), (6,8), (6,8), (8,8), (8,8)] 9 :=
  combine node1773 (move 8 (point 1))
private theorem node1775 : Cert [(0,8), (1,8), (6,8), (6,8), (8,8), (8,8), (8,9), (8,9)] 11 :=
  combine node1774 (move 8 node6)
private theorem node1776 : Cert [(0,9), (1,9), (6,9), (6,9), (8,9), (8,9), (8,9), (8,9)] 12 :=
  ask [(0,9), (1,9), (6,9), (6,9), (8,9), (8,9), (8,9), (8,9)] 5 8 node1766 node1775
private theorem node1777 : Cert [(0,7), (5,7), (5,7), (7,7), (7,7), (7,8), (7,8)] 8 :=
  combine node617 (move 7 node6)
private theorem node1778 : Cert [(0,8), (5,8), (5,8), (7,8), (7,8), (7,8), (7,8)] 9 :=
  ask [(0,8), (5,8), (5,8), (7,8), (7,8), (7,8), (7,8)] 4 7 node613 node1777
private theorem node1779 : Cert [(0,4), (6,14), (11,14), (11,14), (13,14), (13,14), (13,14), (13,14)] 12 :=
  combine node105 (move 6 node1778)
private theorem node1780 : Cert [(0,14), (6,14), (11,14), (11,14), (13,14), (13,14), (13,14), (13,14)] 13 :=
  ask [(0,14), (6,14), (11,14), (11,14), (13,14), (13,14), (13,14), (13,14)] 0 4 (move 5 node1776) node1779
private theorem node1781 : Cert [(0,10), (6,10), (6,10), (10,14), (13,14), (13,14), (13,14), (13,14)] 13 :=
  combine node1302 (move 10 node706)
private theorem node1782 : Cert [(0,14), (6,14), (6,14), (10,14), (13,14), (13,14), (13,14), (13,14)] 14 :=
  ask [(0,14), (6,14), (6,14), (10,14), (13,14), (13,14), (13,14), (13,14)] 2 10 node1780 node1781
private theorem node1783 : Cert [(0,1), (2,4), (2,8)] 6 :=
  combine node4 (move 2 node442)
private theorem node1784 : Cert [(0,4), (2,4), (2,8)] 7 :=
  ask [(0,4), (2,4), (2,8)] 0 1 (move 2 node444) node1783
private theorem node1785 : Cert [(0,8), (2,8), (2,8)] 8 :=
  ask [(0,8), (2,8), (2,8)] 1 4 node1494 node1784
private theorem node1786 : Cert [(0,8), (2,8), (2,8), (8,8)] 8 :=
  combine node1785 (move 8 (point 1))
private theorem node1787 : Cert [(0,5), (2,5), (2,5), (6,7)] 7 :=
  combine node103 (move 6 node4)
private theorem node1788 : Cert [(0,7), (2,7), (2,7), (6,7)] 8 :=
  ask [(0,7), (2,7), (2,7), (6,7)] 2 5 node1586 node1787
private theorem node1789 : Cert [(0,8), (2,8), (2,8), (6,8)] 9 :=
  ask [(0,8), (2,8), (2,8), (6,8)] 3 7 node1786 node1788
private theorem node1790 : Cert [(0,6), (0,6), (4,6)] 7 :=
  ask [(0,6), (0,6), (4,6)] 0 1 (move 2 node1712) node1322
private theorem node1791 : Cert [(0,3), (6,12), (6,12), (10,12)] 9 :=
  combine node43 (move 6 node1790)
private theorem node1792 : Cert [(0,12), (6,12), (6,12), (10,12)] 10 :=
  ask [(0,12), (6,12), (6,12), (10,12)] 0 3 (move 4 node1789) node1791
private theorem node1793 : Cert [(0,12), (6,12), (6,12), (10,12), (12,12)] 10 :=
  combine node1792 (move 12 (point 1))
private theorem node1794 : Cert [(0,12), (6,12), (6,12), (10,12), (12,12), (12,14), (12,14), (12,14)] 14 :=
  combine node1793 (move 12 node33)
private theorem node1795 : Cert [(0,14), (6,14), (6,14), (10,14), (12,14), (12,14), (12,14), (12,14)] 15 :=
  ask [(0,14), (6,14), (6,14), (10,14), (12,14), (12,14), (12,14), (12,14)] 4 12 node1782 node1794
private theorem node1796 : Cert [(0,0), (0,14), (6,14), (6,14), (10,14), (12,14), (12,14), (12,14), (12,14)] 15 :=
  combine (point 1) node1795
private theorem node1797 : Cert [(0,1), (0,14), (6,14), (6,14), (10,14), (12,14), (12,14), (12,14), (12,14)] 16 :=
  ask [(0,1), (0,14), (6,14), (6,14), (10,14), (12,14), (12,14), (12,14), (12,14)] 0 0 (move 1 node1752) node1796
private theorem node1798 : Cert [(0,6), (3,6), (3,6), (5,6), (5,6), (7,9), (7,9)] 11 :=
  combine node1173 (move 7 node31)
private theorem node1799 : Cert [(0,5), (3,5), (3,5), (5,5), (5,5), (5,6)] 7 :=
  combine node1052 (move 5 node4)
private theorem node1800 : Cert [(0,6), (3,6), (3,6), (5,6), (5,6), (5,6)] 9 :=
  ask [(0,6), (3,6), (3,6), (5,6), (5,6), (5,6)] 4 5 node1049 node1799
private theorem node1801 : Cert [(0,6), (3,6), (3,6), (5,6), (5,6), (5,6), (8,9)] 10 :=
  combine node1800 (move 8 node4)
private theorem node1802 : Cert [(0,6), (3,6), (3,6), (5,6), (6,6), (6,6), (6,7)] 9 :=
  combine node1049 (move 6 node4)
private theorem node1803 : Cert [(0,5), (3,5), (3,5), (5,5), (5,5), (5,6), (5,7)] 9 :=
  combine node1052 (move 5 node66)
private theorem node1804 : Cert [(0,6), (3,6), (3,6), (5,6), (5,6), (5,6), (5,7)] 10 :=
  ask [(0,6), (3,6), (3,6), (5,6), (5,6), (5,6), (5,7)] 4 5 node1802 node1803
private theorem node1805 : Cert [(0,6), (3,6), (3,6), (5,6), (5,6), (5,6), (5,9)] 11 :=
  ask [(0,6), (3,6), (3,6), (5,6), (5,6), (5,6), (5,9)] 6 7 node1801 node1804
private theorem node1806 : Cert [(0,6), (3,6), (3,6), (5,6), (5,6), (5,9), (5,9)] 12 :=
  ask [(0,6), (3,6), (3,6), (5,6), (5,6), (5,9), (5,9)] 5 6 node1798 node1805
private theorem node1807 : Cert [(0,1), (5,11), (8,11), (8,11), (10,11), (10,11), (10,14), (10,14)] 13 :=
  combine node4 (move 5 node1806)
private theorem node1808 : Cert [(0,3), (0,3), (2,3), (2,3), (4,6), (4,6)] 8 :=
  combine node537 (move 4 node31)
private theorem node1809 : Cert [(0,3), (0,3), (2,3), (2,3), (2,3), (5,6)] 7 :=
  combine node735 (move 5 node4)
private theorem node1810 : Cert [(0,3), (0,3), (2,3), (3,3), (3,3), (3,4)] 6 :=
  combine node1264 (move 3 node4)
private theorem node1811 : Cert [(0,2), (0,2), (2,2), (2,2), (2,3), (2,4)] 6 :=
  combine node31 (move 2 node68)
private theorem node1812 : Cert [(0,3), (0,3), (2,3), (2,3), (2,3), (2,4)] 7 :=
  ask [(0,3), (0,3), (2,3), (2,3), (2,3), (2,4)] 3 2 node1810 node1811
private theorem node1813 : Cert [(0,3), (0,3), (2,3), (2,3), (2,3), (2,6)] 8 :=
  ask [(0,3), (0,3), (2,3), (2,3), (2,3), (2,6)] 5 4 node1809 node1812
private theorem node1814 : Cert [(0,3), (0,3), (2,3), (2,3), (2,6), (2,6)] 9 :=
  ask [(0,3), (0,3), (2,3), (2,3), (2,6), (2,6)] 4 3 node1808 node1813
private theorem node1815 : Cert [(0,1), (0,4), (8,11), (8,11), (10,11), (10,11), (10,14), (10,14)] 13 :=
  combine node574 (move 8 node1814)
private theorem node1816 : Cert [(0,1), (0,11), (8,11), (8,11), (10,11), (10,11), (10,14), (10,14)] 14 :=
  ask [(0,1), (0,11), (8,11), (8,11), (10,11), (10,11), (10,14), (10,14)] 1 4 node1807 node1815
private theorem node1817 : Cert [(0,2), (1,2), (1,2), (3,5), (3,5)] 6 :=
  combine node129 (move 3 node31)
private theorem node1818 : Cert [(0,2), (1,2), (2,2), (2,2), (2,5)] 5 :=
  combine node21 (move 2 node561)
private theorem node1819 : Cert [(0,1), (1,1), (1,1), (1,2), (1,5)] 5 :=
  combine node4 (move 1 node843)
private theorem node1820 : Cert [(0,2), (1,2), (1,2), (1,2), (1,5)] 6 :=
  ask [(0,2), (1,2), (1,2), (1,2), (1,5)] 2 1 node1818 node1819
private theorem node1821 : Cert [(0,2), (1,2), (1,2), (1,5), (1,5)] 7 :=
  ask [(0,2), (1,2), (1,2), (1,5), (1,5)] 3 2 node1817 node1820
private theorem node1822 : Cert [(0,3), (2,3), (5,7), (6,7), (6,7), (6,10), (6,10)] 10 :=
  combine node46 (move 5 node1821)
private theorem node1823 : Cert [(0,3), (3,3), (3,4)] 3 :=
  combine node44 (move 3 node4)
private theorem node1824 : Cert [(0,3), (2,3), (2,4)] 5 :=
  ask [(0,3), (2,3), (2,4)] 1 2 node1823 node418
private theorem node1825 : Cert [(0,3), (2,3), (2,4), (6,7), (6,7), (6,10), (6,10)] 11 :=
  combine node1824 (move 6 node845)
private theorem node1826 : Cert [(0,3), (2,3), (2,7), (6,7), (6,7), (6,10), (6,10)] 12 :=
  ask [(0,3), (2,3), (2,7), (6,7), (6,7), (6,10), (6,10)] 2 4 node1822 node1825
private theorem node1827 : Cert [(0,1), (4,7), (6,7), (6,11), (10,11), (10,11), (10,14), (10,14)] 13 :=
  combine node4 (move 4 node1826)
private theorem node1828 : Cert [(0,1), (0,5), (4,5), (4,5), (6,8), (6,8)] 9 :=
  combine node540 (move 6 node31)
private theorem node1829 : Cert [(0,1), (0,5), (4,5), (5,5), (5,5), (5,8)] 7 :=
  combine node1744 (move 5 node561)
private theorem node1830 : Cert [(0,1), (0,4), (4,4), (4,4), (4,5), (4,8)] 8 :=
  combine node574 (move 4 node843)
private theorem node1831 : Cert [(0,1), (0,5), (4,5), (4,5), (4,5), (4,8)] 9 :=
  ask [(0,1), (0,5), (4,5), (4,5), (4,5), (4,8)] 3 4 node1829 node1830
private theorem node1832 : Cert [(0,1), (0,5), (4,5), (4,5), (4,8), (4,8)] 10 :=
  ask [(0,1), (0,5), (4,5), (4,5), (4,8), (4,8)] 4 5 node1828 node1831
private theorem node1833 : Cert [(0,1), (0,3), (6,7), (6,11), (10,11), (10,11), (10,14), (10,14)] 13 :=
  combine node557 (move 6 node1832)
private theorem node1834 : Cert [(0,1), (0,7), (6,7), (6,11), (10,11), (10,11), (10,14), (10,14)] 14 :=
  ask [(0,1), (0,7), (6,7), (6,11), (10,11), (10,11), (10,14), (10,14)] 1 3 node1827 node1833
private theorem node1835 : Cert [(0,1), (0,11), (6,11), (6,11), (10,11), (10,11), (10,14), (10,14)] 15 :=
  ask [(0,1), (0,11), (6,11), (6,11), (10,11), (10,11), (10,14), (10,14)] 2 7 node1816 node1834
private theorem node1836 : Cert [(0,1), (0,11), (6,11), (6,11), (10,11), (10,11), (10,14), (10,14), (14,14)] 15 :=
  combine node1835 (move 14 (point 1))
private theorem node1837 : Cert [(0,4), (0,4), (3,4), (4,4), (4,4), (4,6), (4,6), (4,6)] 9 :=
  combine node1439 (move 4 node33)
private theorem node1838 : Cert [(0,3), (0,3), (3,3), (3,3), (3,4), (3,6), (3,6), (3,6)] 10 :=
  combine node535 (move 3 node1250)
private theorem node1839 : Cert [(0,4), (0,4), (3,4), (3,4), (3,4), (3,6), (3,6), (3,6)] 11 :=
  ask [(0,4), (0,4), (3,4), (3,4), (3,4), (3,6), (3,6), (3,6)] 3 3 node1837 node1838
private theorem node1840 : Cert [(0,5), (4,5), (4,5), (4,5), (4,7), (4,7), (7,7)] 9 :=
  combine node780 (move 7 (point 1))
private theorem node1841 : Cert [(0,5), (4,5), (4,5), (5,5), (5,6), (5,6), (5,6)] 7 :=
  combine node403 (move 5 node11)
private theorem node1842 : Cert [(0,4), (4,4), (4,4), (4,4), (4,6), (4,6), (4,6)] 7 :=
  combine node406 (move 4 node33)
private theorem node1843 : Cert [(0,5), (4,5), (4,5), (4,5), (4,6), (4,6), (4,6)] 8 :=
  ask [(0,5), (4,5), (4,5), (4,5), (4,6), (4,6), (4,6)] 3 4 node1841 node1842
private theorem node1844 : Cert [(0,5), (4,5), (4,5), (4,5), (4,7), (4,7), (4,7)] 10 :=
  ask [(0,5), (4,5), (4,5), (4,5), (4,7), (4,7), (4,7)] 6 6 node1840 node1843
private theorem node1845 : Cert [(0,1), (1,6), (5,6), (5,6), (5,6), (5,8), (5,8), (5,8)] 11 :=
  combine node4 (move 1 node1844)
private theorem node1846 : Cert [(0,6), (1,6), (5,6), (5,6), (5,6), (5,8), (5,8), (5,8)] 12 :=
  ask [(0,6), (1,6), (5,6), (5,6), (5,6), (5,8), (5,8), (5,8)] 0 1 (move 2 node1839) node1845
private theorem node1847 : Cert [(0,1), (1,1), (1,3), (1,3), (1,3)] 5 :=
  combine node4 (move 1 node34)
private theorem node1848 : Cert [(0,0), (0,0), (0,3), (0,3), (0,3)] 5 :=
  combine (point 1) node82
private theorem node1849 : Cert [(0,1), (0,1), (0,3), (0,3), (0,3)] 6 :=
  ask [(0,1), (0,1), (0,3), (0,3), (0,3)] 1 0 node1847 node1848
private theorem node1850 : Cert [(0,4), (1,4), (1,4), (5,6), (5,6), (5,8), (5,8), (5,8)] 12 :=
  combine node449 (move 5 node1849)
private theorem node1851 : Cert [(0,6), (1,6), (1,6), (5,6), (5,6), (5,8), (5,8), (5,8)] 13 :=
  ask [(0,6), (1,6), (1,6), (5,6), (5,6), (5,8), (5,8), (5,8)] 2 4 node1846 node1850
private theorem node1852 : Cert [(0,5), (0,5), (4,5), (5,5), (5,7), (5,7), (5,7)] 10 :=
  combine node152 (move 5 node33)
private theorem node1853 : Cert [(0,4), (0,4), (4,4), (4,4), (4,7), (4,7), (4,7)] 10 :=
  combine node157 (move 4 node81)
private theorem node1854 : Cert [(0,5), (0,5), (4,5), (4,5), (4,7), (4,7), (4,7)] 11 :=
  ask [(0,5), (0,5), (4,5), (4,5), (4,7), (4,7), (4,7)] 3 4 node1852 node1853
private theorem node1855 : Cert [(0,3), (5,10), (5,10), (9,10), (9,10), (9,12), (9,12), (9,12)] 13 :=
  combine node43 (move 5 node1854)
private theorem node1856 : Cert [(0,10), (5,10), (5,10), (9,10), (9,10), (9,12), (9,12), (9,12)] 14 :=
  ask [(0,10), (5,10), (5,10), (9,10), (9,10), (9,12), (9,12), (9,12)] 0 3 (move 4 node1851) node1855
private theorem node1857 : Cert [(0,0), (0,10), (5,10), (5,10), (9,10), (9,10), (9,12), (9,12), (9,12)] 14 :=
  combine (point 1) node1856
private theorem node1858 : Cert [(0,7), (5,7), (6,7), (7,7), (7,7), (7,9), (7,9), (7,9)] 10 :=
  combine node999 (move 7 node33)
private theorem node1859 : Cert [(0,6), (5,6), (6,6), (6,6), (6,7), (6,9), (6,9), (6,9)] 10 :=
  combine node391 (move 6 node1250)
private theorem node1860 : Cert [(0,7), (5,7), (6,7), (6,7), (6,7), (6,9), (6,9), (6,9)] 11 :=
  ask [(0,7), (5,7), (6,7), (6,7), (6,7), (6,9), (6,9), (6,9)] 3 6 node1858 node1859
private theorem node1861 : Cert [(0,1), (0,1), (0,1), (0,3), (0,3), (3,3)] 6 :=
  combine node1456 (move 3 (point 1))
private theorem node1862 : Cert [(0,1), (0,1), (1,1), (1,2), (1,2), (1,2)] 4 :=
  combine node6 (move 1 node12)
private theorem node1863 : Cert [(0,0), (0,0), (0,0), (0,2), (0,2), (0,2)] 4 :=
  combine (point 1) node35
private theorem node1864 : Cert [(0,1), (0,1), (0,1), (0,2), (0,2), (0,2)] 5 :=
  ask [(0,1), (0,1), (0,1), (0,2), (0,2), (0,2)] 2 0 node1862 node1863
private theorem node1865 : Cert [(0,1), (0,1), (0,1), (0,3), (0,3), (0,3)] 7 :=
  ask [(0,1), (0,1), (0,1), (0,3), (0,3), (0,3)] 5 2 node1861 node1864
private theorem node1866 : Cert [(0,4), (2,4), (6,7), (6,7), (6,7), (6,9), (6,9), (6,9)] 11 :=
  combine node170 (move 6 node1865)
private theorem node1867 : Cert [(0,7), (2,7), (6,7), (6,7), (6,7), (6,9), (6,9), (6,9)] 12 :=
  ask [(0,7), (2,7), (6,7), (6,7), (6,7), (6,9), (6,9), (6,9)] 1 4 node1860 node1866
private theorem node1868 : Cert [(0,5), (2,5), (2,5), (6,7), (6,7), (6,9), (6,9), (6,9)] 12 :=
  combine node103 (move 6 node1849)
private theorem node1869 : Cert [(0,7), (2,7), (2,7), (6,7), (6,7), (6,9), (6,9), (6,9)] 13 :=
  ask [(0,7), (2,7), (2,7), (6,7), (6,7), (6,9), (6,9), (6,9)] 2 5 node1867 node1868
private theorem node1870 : Cert [(0,3), (6,11), (6,11), (10,11), (10,11), (10,13), (10,13), (10,13)] 13 :=
  combine node43 (move 6 node1854)
private theorem node1871 : Cert [(0,11), (6,11), (6,11), (10,11), (10,11), (10,13), (10,13), (10,13)] 14 :=
  ask [(0,11), (6,11), (6,11), (10,11), (10,11), (10,13), (10,13), (10,13)] 0 3 (move 4 node1869) node1870
private theorem node1872 : Cert [(0,0), (0,11), (6,11), (6,11), (10,11), (10,11), (10,13), (10,13), (10,13)] 14 :=
  combine (point 1) node1871
private theorem node1873 : Cert [(0,1), (0,11), (6,11), (6,11), (10,11), (10,11), (10,13), (10,13), (10,13)] 15 :=
  ask [(0,1), (0,11), (6,11), (6,11), (10,11), (10,11), (10,13), (10,13), (10,13)] 0 0 (move 1 node1857) node1872
private theorem node1874 : Cert [(0,1), (0,11), (6,11), (6,11), (10,11), (10,11), (10,14), (10,14), (10,14)] 16 :=
  ask [(0,1), (0,11), (6,11), (6,11), (10,11), (10,11), (10,14), (10,14), (10,14)] 8 13 node1836 node1873
private theorem node1875 : Cert [(0,1), (0,14), (6,14), (6,14), (10,14), (10,14), (10,14), (10,14), (10,14)] 17 :=
  ask [(0,1), (0,14), (6,14), (6,14), (10,14), (10,14), (10,14), (10,14), (10,14)] 5 11 node1797 node1874
private theorem node1876 : Cert [(0,3), (3,3), (3,6), (3,6), (3,6), (3,6)] 8 :=
  combine node44 (move 3 node83)
private theorem node1877 : Cert [(0,6), (3,6), (3,6), (3,6), (3,6), (3,6)] 9 :=
  ask [(0,6), (3,6), (3,6), (3,6), (3,6), (3,6)] 1 3 node410 node1876
private theorem node1878 : Cert [(0,1), (0,5), (0,5), (8,14), (11,14), (11,14), (11,14), (11,14), (11,14)] 15 :=
  combine node1354 (move 8 node1877)
private theorem node1879 : Cert [(0,1), (2,5), (2,5), (2,7)] 7 :=
  combine node4 (move 2 node427)
private theorem node1880 : Cert [(0,1), (0,1), (3,5), (3,7)] 6 :=
  combine node6 (move 3 node578)
private theorem node1881 : Cert [(0,1), (0,1), (0,5), (0,7)] 7 :=
  ask [(0,1), (0,1), (0,5), (0,7)] 2 2 node1880 node1217
private theorem node1882 : Cert [(0,1), (0,5), (0,5), (0,7)] 8 :=
  ask [(0,1), (0,5), (0,5), (0,7)] 1 1 node1879 node1881
private theorem node1883 : Cert [(0,1), (0,5), (0,5), (0,7), (11,14), (11,14), (11,14), (11,14), (11,14)] 15 :=
  combine node1882 (move 11 node91)
private theorem node1884 : Cert [(0,1), (0,5), (0,5), (0,14), (11,14), (11,14), (11,14), (11,14), (11,14)] 16 :=
  ask [(0,1), (0,5), (0,5), (0,14), (11,14), (11,14), (11,14), (11,14), (11,14)] 3 7 node1878 node1883
private theorem node1885 : Cert [(0,1), (2,5), (2,5), (2,10)] 8 :=
  combine node4 (move 2 node1677)
private theorem node1886 : Cert [(0,1), (0,1), (0,5), (7,10)] 7 :=
  combine node441 (move 7 node43)
private theorem node1887 : Cert [(0,1), (0,1), (0,5), (0,10)] 8 :=
  ask [(0,1), (0,1), (0,5), (0,10)] 3 6 node1886 node846
private theorem node1888 : Cert [(0,1), (0,5), (0,5), (0,10)] 9 :=
  ask [(0,1), (0,5), (0,5), (0,10)] 1 1 node1885 node1887
private theorem node1889 : Cert [(0,1), (0,5), (0,5), (0,10), (10,10), (10,14), (10,14), (10,14), (10,14)] 16 :=
  combine node1888 (move 10 node1407)
private theorem node1890 : Cert [(0,1), (0,5), (0,5), (0,14), (10,14), (10,14), (10,14), (10,14), (10,14)] 17 :=
  ask [(0,1), (0,5), (0,5), (0,14), (10,14), (10,14), (10,14), (10,14), (10,14)] 4 10 node1884 node1889
private theorem node1891 : Cert [(0,1), (0,14), (0,14), (0,14), (10,14), (10,14), (10,14), (10,14), (10,14)] 18 :=
  ask [(0,1), (0,14), (0,14), (0,14), (10,14), (10,14), (10,14), (10,14), (10,14)] 2 5 node1875 node1890
private theorem node1892 : Cert [(0,1), (0,15), (0,15), (0,15), (10,15), (10,15), (10,15), (10,15), (10,15)] 19 :=
  ask [(0,1), (0,15), (0,15), (0,15), (10,15), (10,15), (10,15), (10,15), (10,15)] 8 14 node1700 node1891
private theorem node1893 : Cert [(0,2), (2,2), (2,5), (4,5)] 5 :=
  combine node45 (move 2 node46)
private theorem node1894 : Cert [(0,1), (1,1), (1,5), (4,5)] 5 :=
  combine node384 (move 1 node107)
private theorem node1895 : Cert [(0,2), (1,2), (1,5), (4,5)] 6 :=
  ask [(0,2), (1,2), (1,5), (4,5)] 1 1 node1893 node1894
private theorem node1896 : Cert [(0,5), (1,5), (1,5), (4,5)] 7 :=
  ask [(0,5), (1,5), (1,5), (4,5)] 1 2 node802 node1895
private theorem node1897 : Cert [(0,1), (4,9), (5,9), (5,9), (8,9)] 8 :=
  combine node4 (move 4 node1896)
private theorem node1898 : Cert [(0,1), (0,3), (5,9), (5,9), (8,9)] 8 :=
  combine node557 (move 5 node874)
private theorem node1899 : Cert [(0,1), (0,9), (5,9), (5,9), (8,9)] 9 :=
  ask [(0,1), (0,9), (5,9), (5,9), (8,9)] 1 3 node1897 node1898
private theorem node1900 : Cert [(0,1), (0,9), (5,9), (5,9), (8,9), (10,15), (10,15), (10,15), (10,15)] 17 :=
  combine node1899 (move 10 node487)
private theorem node1901 : Cert [(0,0), (0,0), (0,6), (0,6), (0,6)] 7 :=
  combine (point 1) node497
private theorem node1902 : Cert [(0,5), (1,5), (4,5), (5,5), (5,5), (5,11), (5,11), (5,11)] 13 :=
  combine node1019 (move 5 node1901)
private theorem node1903 : Cert [(0,0), (0,1), (0,7), (0,7), (0,7)] 9 :=
  combine (point 1) node895
private theorem node1904 : Cert [(0,0), (0,0), (0,1), (0,7), (0,7), (0,7)] 9 :=
  combine (point 1) node1903
private theorem node1905 : Cert [(0,4), (1,4), (4,4), (4,4), (4,5), (4,11), (4,11), (4,11)] 13 :=
  combine node198 (move 4 node1904)
private theorem node1906 : Cert [(0,5), (1,5), (4,5), (4,5), (4,5), (4,11), (4,11), (4,11)] 14 :=
  ask [(0,5), (1,5), (4,5), (4,5), (4,5), (4,11), (4,11), (4,11)] 3 4 node1902 node1905
private theorem node1907 : Cert [(0,1), (4,9), (5,9), (8,9), (8,9), (8,9), (8,15), (8,15), (8,15)] 15 :=
  combine node4 (move 4 node1906)
private theorem node1908 : Cert [(0,4), (3,4), (4,4), (4,4), (4,10), (4,10), (4,10)] 11 :=
  combine node107 (move 4 node1901)
private theorem node1909 : Cert [(0,3), (3,3), (3,3), (3,4), (3,10), (3,10), (3,10)] 11 :=
  combine node43 (move 3 node1904)
private theorem node1910 : Cert [(0,4), (3,4), (3,4), (3,4), (3,10), (3,10), (3,10)] 12 :=
  ask [(0,4), (3,4), (3,4), (3,4), (3,10), (3,10), (3,10)] 2 3 node1908 node1909
private theorem node1911 : Cert [(0,1), (0,3), (5,9), (8,9), (8,9), (8,9), (8,15), (8,15), (8,15)] 15 :=
  combine node557 (move 5 node1910)
private theorem node1912 : Cert [(0,1), (0,9), (5,9), (8,9), (8,9), (8,9), (8,15), (8,15), (8,15)] 16 :=
  ask [(0,1), (0,9), (5,9), (8,9), (8,9), (8,9), (8,15), (8,15), (8,15)] 1 3 node1907 node1911
private theorem node1913 : Cert [(0,1), (0,1), (3,7), (3,7), (6,7)] 7 :=
  combine node6 (move 3 node874)
private theorem node1914 : Cert [(0,1), (0,1), (0,2), (0,7), (7,7)] 6 :=
  combine node1217 (move 7 (point 1))
private theorem node1915 : Cert [(0,1), (0,1), (0,2), (0,6), (6,6)] 6 :=
  combine node1666 (move 6 (point 1))
private theorem node1916 : Cert [(0,1), (0,1), (0,2), (0,7), (6,7)] 7 :=
  ask [(0,1), (0,1), (0,2), (0,7), (6,7)] 4 6 node1914 node1915
private theorem node1917 : Cert [(0,1), (0,1), (0,7), (0,7), (6,7)] 8 :=
  ask [(0,1), (0,1), (0,7), (0,7), (6,7)] 2 2 node1913 node1916
private theorem node1918 : Cert [(0,1), (0,1), (2,5), (2,5), (2,5)] 7 :=
  combine node6 (move 2 node81)
private theorem node1919 : Cert [(0,1), (0,1), (0,5), (0,5), (0,5)] 8 :=
  ask [(0,1), (0,1), (0,5), (0,5), (0,5)] 2 1 node1918 node1360
private theorem node1920 : Cert [(0,1), (0,1), (0,7), (0,7), (0,7)] 9 :=
  ask [(0,1), (0,1), (0,7), (0,7), (0,7)] 4 5 node1917 node1919
private theorem node1921 : Cert [(0,1), (0,7), (5,7), (5,7), (8,9), (8,9), (8,15), (8,15), (8,15)] 16 :=
  combine node230 (move 8 node1920)
private theorem node1922 : Cert [(0,1), (0,9), (5,9), (5,9), (8,9), (8,9), (8,15), (8,15), (8,15)] 17 :=
  ask [(0,1), (0,9), (5,9), (5,9), (8,9), (8,9), (8,15), (8,15), (8,15)] 3 7 node1912 node1921
private theorem node1923 : Cert [(0,1), (0,9), (5,9), (5,9), (8,9), (8,15), (8,15), (8,15), (8,15)] 18 :=
  ask [(0,1), (0,9), (5,9), (5,9), (8,9), (8,15), (8,15), (8,15), (8,15)] 5 9 node1900 node1922
private theorem node1924 : Cert [(0,3), (2,3), (4,9), (4,9), (4,9), (4,9)] 11 :=
  combine node46 (move 4 node487)
private theorem node1925 : Cert [(0,3), (2,3), (2,3), (5,9), (5,9), (8,9)] 9 :=
  combine node173 (move 5 node874)
private theorem node1926 : Cert [(0,3), (2,3), (2,3), (4,4)] 4 :=
  combine node173 (move 4 (point 1))
private theorem node1927 : Cert [(0,3), (2,3), (2,3), (2,4)] 5 :=
  ask [(0,3), (2,3), (2,3), (2,4)] 3 3 node1926 node51
private theorem node1928 : Cert [(0,3), (2,3), (2,3), (2,4), (7,9)] 7 :=
  combine node1927 (move 7 node29)
private theorem node1929 : Cert [(0,3), (2,3), (2,3), (2,4), (5,6)] 6 :=
  combine node1927 (move 5 node4)
private theorem node1930 : Cert [(0,3), (2,3), (3,3), (3,4), (3,4)] 5 :=
  combine node47 (move 3 node6)
private theorem node1931 : Cert [(0,2), (2,2), (2,2), (2,4), (2,4)] 5 :=
  combine node49 (move 2 node31)
private theorem node1932 : Cert [(0,3), (2,3), (2,3), (2,4), (2,4)] 6 :=
  ask [(0,3), (2,3), (2,3), (2,4), (2,4)] 2 2 node1930 node1931
private theorem node1933 : Cert [(0,3), (2,3), (2,3), (2,4), (2,6)] 7 :=
  ask [(0,3), (2,3), (2,3), (2,4), (2,6)] 4 4 node1929 node1932
private theorem node1934 : Cert [(0,3), (2,3), (2,3), (2,4), (2,9)] 8 :=
  ask [(0,3), (2,3), (2,3), (2,4), (2,9)] 4 6 node1928 node1933
private theorem node1935 : Cert [(0,3), (2,3), (2,3), (2,4), (2,9), (9,9)] 8 :=
  combine node1934 (move 9 (point 1))
private theorem node1936 : Cert [(0,3), (2,3), (2,3), (2,4), (6,8)] 7 :=
  combine node1927 (move 6 node29)
private theorem node1937 : Cert [(0,3), (2,3), (3,3), (3,4), (3,5)] 6 :=
  combine node47 (move 3 node66)
private theorem node1938 : Cert [(0,2), (2,2), (2,2), (2,4), (2,5)] 6 :=
  combine node49 (move 2 node208)
private theorem node1939 : Cert [(0,3), (2,3), (2,3), (2,4), (2,5)] 7 :=
  ask [(0,3), (2,3), (2,3), (2,4), (2,5)] 2 2 node1937 node1938
private theorem node1940 : Cert [(0,3), (2,3), (2,3), (2,4), (2,8)] 8 :=
  ask [(0,3), (2,3), (2,3), (2,4), (2,8)] 4 5 node1936 node1939
private theorem node1941 : Cert [(0,3), (2,3), (2,3), (2,4), (2,8), (8,8)] 8 :=
  combine node1940 (move 8 (point 1))
private theorem node1942 : Cert [(0,3), (2,3), (2,3), (2,4), (2,9), (8,9)] 9 :=
  ask [(0,3), (2,3), (2,3), (2,4), (2,9), (8,9)] 5 8 node1935 node1941
private theorem node1943 : Cert [(0,3), (2,3), (2,3), (2,9), (2,9), (8,9)] 10 :=
  ask [(0,3), (2,3), (2,3), (2,9), (2,9), (8,9)] 3 4 node1925 node1942
private theorem node1944 : Cert [(0,3), (2,3), (2,3), (4,7), (4,7), (4,7)] 9 :=
  combine node173 (move 4 node81)
private theorem node1945 : Cert [(0,3), (2,3), (3,3), (3,3), (3,7), (3,7)] 8 :=
  combine node46 (move 3 node1352)
private theorem node1946 : Cert [(0,2), (2,2), (2,2), (2,3), (2,7), (2,7)] 8 :=
  combine node29 (move 2 node1359)
private theorem node1947 : Cert [(0,3), (2,3), (2,3), (2,3), (2,7), (2,7)] 9 :=
  ask [(0,3), (2,3), (2,3), (2,3), (2,7), (2,7)] 2 2 node1945 node1946
private theorem node1948 : Cert [(0,3), (2,3), (2,3), (2,7), (2,7), (2,7)] 10 :=
  ask [(0,3), (2,3), (2,3), (2,7), (2,7), (2,7)] 3 3 node1944 node1947
private theorem node1949 : Cert [(0,3), (2,3), (2,3), (2,9), (2,9), (2,9)] 11 :=
  ask [(0,3), (2,3), (2,3), (2,9), (2,9), (2,9)] 5 7 node1943 node1948
private theorem node1950 : Cert [(0,3), (2,3), (2,9), (2,9), (2,9), (2,9)] 12 :=
  ask [(0,3), (2,3), (2,9), (2,9), (2,9), (2,9)] 2 3 node1924 node1949
private theorem node1951 : Cert [(0,1), (0,4), (0,4), (6,9), (8,9), (8,15), (8,15), (8,15), (8,15)] 17 :=
  combine node494 (move 6 node1950)
private theorem node1952 : Cert [(0,1), (0,4), (4,4), (4,5)] 5 :=
  combine node574 (move 4 node5)
private theorem node1953 : Cert [(0,1), (0,3), (3,3), (3,5)] 5 :=
  combine node557 (move 3 node30)
private theorem node1954 : Cert [(0,1), (0,4), (3,4), (3,5)] 6 :=
  ask [(0,1), (0,4), (3,4), (3,5)] 2 3 node1952 node1953
private theorem node1955 : Cert [(0,1), (0,4), (0,4), (0,5)] 7 :=
  ask [(0,1), (0,4), (0,4), (0,5)] 2 2 node1954 node867
private theorem node1956 : Cert [(0,1), (2,7), (2,7), (2,7), (2,7)] 9 :=
  combine node4 (move 2 node487)
private theorem node1957 : Cert [(0,1), (0,7), (0,7), (0,7), (0,7)] 10 :=
  ask [(0,1), (0,7), (0,7), (0,7), (0,7)] 1 1 node1956 node1920
private theorem node1958 : Cert [(0,1), (0,4), (0,4), (0,5), (8,9), (8,15), (8,15), (8,15), (8,15)] 17 :=
  combine node1955 (move 8 node1957)
private theorem node1959 : Cert [(0,1), (0,4), (0,4), (0,9), (8,9), (8,15), (8,15), (8,15), (8,15)] 18 :=
  ask [(0,1), (0,4), (0,4), (0,9), (8,9), (8,15), (8,15), (8,15), (8,15)] 3 5 node1951 node1958
private theorem node1960 : Cert [(0,1), (0,9), (0,9), (0,9), (8,9), (8,15), (8,15), (8,15), (8,15)] 19 :=
  ask [(0,1), (0,9), (0,9), (0,9), (8,9), (8,15), (8,15), (8,15), (8,15)] 2 4 node1923 node1959
private theorem node1961 : Cert [(0,1), (0,15), (0,15), (0,15), (8,15), (8,15), (8,15), (8,15), (8,15)] 20 :=
  ask [(0,1), (0,15), (0,15), (0,15), (8,15), (8,15), (8,15), (8,15), (8,15)] 4 9 node1892 node1960
private theorem node1962 : Cert [(0,15), (0,15), (0,15), (0,15), (8,15), (8,15), (8,15), (8,15), (8,15)] 21 :=
  ask [(0,15), (0,15), (0,15), (0,15), (8,15), (8,15), (8,15), (8,15), (8,15)] 0 1 (move 2 node1262) node1961
private theorem node1963 : Cert [(0,7), (0,7), (0,7), (0,7), (6,7), (10,15), (11,15), (11,15), (14,15)] 17 :=
  combine node926 (move 10 node1896)
private theorem node1964 : Cert [(0,5), (0,5), (4,5), (5,5), (5,5), (5,7)] 8 :=
  combine node153 (move 5 node29)
private theorem node1965 : Cert [(0,4), (0,4), (4,4), (4,4), (4,5), (4,7)] 8 :=
  combine node157 (move 4 node557)
private theorem node1966 : Cert [(0,5), (0,5), (4,5), (4,5), (4,5), (4,7)] 9 :=
  ask [(0,5), (0,5), (4,5), (4,5), (4,5), (4,7)] 3 4 node1964 node1965
private theorem node1967 : Cert [(0,3), (0,3), (0,3), (4,5), (4,5), (4,7)] 9 :=
  combine node81 (move 4 node562)
private theorem node1968 : Cert [(0,5), (0,5), (0,5), (4,5), (4,5), (4,7)] 10 :=
  ask [(0,5), (0,5), (0,5), (4,5), (4,5), (4,7)] 2 3 node1966 node1967
private theorem node1969 : Cert [(0,3), (1,3), (3,3), (3,3), (3,5)] 6 :=
  combine node125 (move 3 node59)
private theorem node1970 : Cert [(0,2), (1,2), (2,2), (2,3), (2,5)] 6 :=
  combine node21 (move 2 node558)
private theorem node1971 : Cert [(0,3), (1,3), (2,3), (2,3), (2,5)] 7 :=
  ask [(0,3), (1,3), (2,3), (2,3), (2,5)] 2 2 node1969 node1970
private theorem node1972 : Cert [(0,2), (4,6), (5,6), (5,6), (5,8)] 7 :=
  combine node29 (move 4 node564)
private theorem node1973 : Cert [(0,6), (4,6), (5,6), (5,6), (5,8)] 8 :=
  ask [(0,6), (4,6), (5,6), (5,6), (5,8)] 0 2 (move 3 node1971) node1972
private theorem node1974 : Cert [(0,0), (0,6), (4,6), (5,6), (5,6), (5,8)] 8 :=
  combine (point 1) node1973
private theorem node1975 : Cert [(0,2), (0,2), (2,2), (2,2), (2,4)] 5 :=
  combine node31 (move 2 node59)
private theorem node1976 : Cert [(0,1), (0,1), (1,1), (1,2), (1,4)] 5 :=
  combine node6 (move 1 node558)
private theorem node1977 : Cert [(0,2), (0,2), (1,2), (1,2), (1,4)] 6 :=
  ask [(0,2), (0,2), (1,2), (1,2), (1,4)] 2 1 node1975 node1976
private theorem node1978 : Cert [(0,1), (2,4), (3,4), (3,4), (3,6)] 6 :=
  combine node4 (move 2 node564)
private theorem node1979 : Cert [(0,4), (2,4), (3,4), (3,4), (3,6)] 7 :=
  ask [(0,4), (2,4), (3,4), (3,4), (3,6)] 0 1 (move 2 node1977) node1978
private theorem node1980 : Cert [(0,2), (5,7), (6,7), (6,7), (6,9)] 7 :=
  combine node29 (move 5 node564)
private theorem node1981 : Cert [(0,7), (5,7), (6,7), (6,7), (6,9)] 8 :=
  ask [(0,7), (5,7), (6,7), (6,7), (6,9)] 0 2 (move 3 node1979) node1980
private theorem node1982 : Cert [(0,0), (0,7), (5,7), (6,7), (6,7), (6,9)] 8 :=
  combine (point 1) node1981
private theorem node1983 : Cert [(0,1), (0,7), (5,7), (6,7), (6,7), (6,9)] 9 :=
  ask [(0,1), (0,7), (5,7), (6,7), (6,7), (6,9)] 0 0 (move 1 node1974) node1982
private theorem node1984 : Cert [(0,1), (0,4), (0,4), (6,7), (6,7), (6,9)] 9 :=
  combine node494 (move 6 node562)
private theorem node1985 : Cert [(0,1), (0,7), (0,7), (6,7), (6,7), (6,9)] 10 :=
  ask [(0,1), (0,7), (0,7), (6,7), (6,7), (6,9)] 2 4 node1983 node1984
private theorem node1986 : Cert [(0,7), (0,7), (0,7), (6,7), (6,7), (6,9)] 11 :=
  ask [(0,7), (0,7), (0,7), (6,7), (6,7), (6,9)] 0 1 (move 2 node1968) node1985
private theorem node1987 : Cert [(0,5), (0,5), (0,5), (0,5), (6,7), (6,9)] 11 :=
  combine node487 (move 6 node557)
private theorem node1988 : Cert [(0,7), (0,7), (0,7), (0,7), (6,7), (6,9)] 12 :=
  ask [(0,7), (0,7), (0,7), (0,7), (6,7), (6,9)] 3 5 node1986 node1987
private theorem node1989 : Cert [(0,7), (0,7), (0,7), (0,7), (6,7), (6,9), (11,15), (11,15), (14,15)] 17 :=
  combine node1988 (move 11 node874)
private theorem node1990 : Cert [(0,7), (0,7), (0,7), (0,7), (6,7), (6,15), (11,15), (11,15), (14,15)] 18 :=
  ask [(0,7), (0,7), (0,7), (0,7), (6,7), (6,15), (11,15), (11,15), (14,15)] 5 9 node1963 node1989
private theorem node1991 : Cert [(0,0), (0,2), (0,7), (6,7)] 6 :=
  combine (point 1) node680
private theorem node1992 : Cert [(0,2), (0,2), (0,7), (6,7)] 7 :=
  ask [(0,2), (0,2), (0,7), (6,7)] 0 0 (move 1 node669) node1991
private theorem node1993 : Cert [(0,7), (0,7), (0,7), (6,7), (6,7), (8,10), (8,10), (8,15), (14,15)] 16 :=
  combine node924 (move 8 node1992)
private theorem node1994 : Cert [(0,7), (0,7), (0,7), (6,7), (7,7), (7,7), (7,10)] 11 :=
  combine node946 (move 7 node43)
private theorem node1995 : Cert [(0,6), (0,6), (0,6), (6,6), (6,6), (6,7), (6,10)] 11 :=
  combine node947 (move 6 node574)
private theorem node1996 : Cert [(0,7), (0,7), (0,7), (6,7), (6,7), (6,7), (6,10)] 12 :=
  ask [(0,7), (0,7), (0,7), (6,7), (6,7), (6,7), (6,10)] 4 6 node1994 node1995
private theorem node1997 : Cert [(0,7), (0,7), (0,7), (6,7), (6,7), (6,7), (6,10), (12,15), (14,15)] 15 :=
  combine node1996 (move 12 node46)
private theorem node1998 : Cert [(0,7), (0,7), (0,7), (6,7), (7,7), (7,7), (7,10), (7,11)] 13 :=
  combine node946 (move 7 node832)
private theorem node1999 : Cert [(0,1), (2,4), (2,5)] 5 :=
  combine node4 (move 2 node208)
private theorem node2000 : Cert [(0,1), (0,4), (0,5)] 6 :=
  ask [(0,1), (0,4), (0,5)] 1 1 node1999 node441
private theorem node2001 : Cert [(0,6), (0,6), (0,6), (6,6), (6,6), (6,7), (6,10), (6,11)] 13 :=
  combine node947 (move 6 node2000)
private theorem node2002 : Cert [(0,7), (0,7), (0,7), (6,7), (6,7), (6,7), (6,10), (6,11)] 14 :=
  ask [(0,7), (0,7), (0,7), (6,7), (6,7), (6,7), (6,10), (6,11)] 4 6 node1998 node2001
private theorem node2003 : Cert [(0,7), (0,7), (0,7), (6,7), (6,7), (6,7), (6,10), (6,11), (14,15)] 15 :=
  combine node2002 (move 14 node4)
private theorem node2004 : Cert [(0,7), (0,7), (0,7), (6,7), (6,7), (6,7), (6,10), (6,15), (14,15)] 16 :=
  ask [(0,7), (0,7), (0,7), (6,7), (6,7), (6,7), (6,10), (6,15), (14,15)] 7 11 node1997 node2003
private theorem node2005 : Cert [(0,7), (0,7), (0,7), (6,7), (6,7), (6,10), (6,10), (6,15), (14,15)] 17 :=
  ask [(0,7), (0,7), (0,7), (6,7), (6,7), (6,10), (6,10), (6,15), (14,15)] 5 7 node1993 node2004
private theorem node2006 : Cert [(0,1), (0,4), (0,4), (6,9), (8,9)] 8 :=
  combine node494 (move 6 node46)
private theorem node2007 : Cert [(0,1), (0,4), (0,4), (0,5), (8,9)] 8 :=
  combine node1955 (move 8 node4)
private theorem node2008 : Cert [(0,1), (0,4), (0,4), (0,9), (8,9)] 9 :=
  ask [(0,1), (0,4), (0,4), (0,9), (8,9)] 3 5 node2006 node2007
private theorem node2009 : Cert [(0,5), (0,5), (0,5), (0,5), (6,7), (6,10), (6,10), (6,15), (14,15)] 17 :=
  combine node487 (move 6 node2008)
private theorem node2010 : Cert [(0,7), (0,7), (0,7), (0,7), (6,7), (6,10), (6,10), (6,15), (14,15)] 18 :=
  ask [(0,7), (0,7), (0,7), (0,7), (6,7), (6,10), (6,10), (6,15), (14,15)] 3 5 node2005 node2009
private theorem node2011 : Cert [(0,7), (0,7), (0,7), (0,7), (6,7), (6,15), (6,15), (6,15), (14,15)] 19 :=
  ask [(0,7), (0,7), (0,7), (0,7), (6,7), (6,15), (6,15), (6,15), (14,15)] 6 10 node1990 node2010
private theorem node2012 : Cert [(0,1), (1,6), (5,6), (5,6)] 6 :=
  combine node4 (move 1 node131)
private theorem node2013 : Cert [(0,6), (1,6), (5,6), (5,6)] 7 :=
  ask [(0,6), (1,6), (5,6), (5,6)] 0 1 (move 2 node503) node2012
private theorem node2014 : Cert [(0,3), (5,10), (9,10), (9,10)] 7 :=
  combine node43 (move 5 node131)
private theorem node2015 : Cert [(0,10), (5,10), (9,10), (9,10)] 8 :=
  ask [(0,10), (5,10), (9,10), (9,10)] 0 3 (move 4 node2013) node2014
private theorem node2016 : Cert [(0,8), (5,8), (5,8), (9,10)] 8 :=
  combine node1494 (move 9 node4)
private theorem node2017 : Cert [(0,10), (5,10), (5,10), (9,10)] 9 :=
  ask [(0,10), (5,10), (5,10), (9,10)] 2 8 node2015 node2016
private theorem node2018 : Cert [(0,4), (0,4), (0,4), (0,4), (4,4), (4,14), (9,14), (9,14), (13,14)] 16 :=
  combine node979 (move 4 node2017)
private theorem node2019 : Cert [(0,3), (0,3), (0,3), (0,3), (0,3), (7,14), (9,14), (9,14), (13,14)] 15 :=
  combine node91 (move 7 node1788)
private theorem node2020 : Cert [(0,3), (0,3), (0,3), (0,3), (3,3), (3,6)] 8 :=
  combine node83 (move 3 node78)
private theorem node2021 : Cert [(0,0), (0,0), (0,0), (0,4)] 3 :=
  combine (point 1) node431
private theorem node2022 : Cert [(0,1), (0,1), (1,1), (1,1), (1,1), (1,5)] 5 :=
  combine node6 (move 1 node2021)
private theorem node2023 : Cert [(0,0), (0,1), (0,1), (0,5)] 5 :=
  combine (point 1) node441
private theorem node2024 : Cert [(0,0), (0,0), (0,1), (0,1), (0,5)] 5 :=
  combine (point 1) node2023
private theorem node2025 : Cert [(0,0), (0,0), (0,0), (0,1), (0,1), (0,5)] 5 :=
  combine (point 1) node2024
private theorem node2026 : Cert [(0,1), (0,1), (0,1), (0,1), (0,1), (0,5)] 6 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,1), (0,5)] 2 0 node2022 node2025
private theorem node2027 : Cert [(0,1), (0,1), (1,1), (1,1), (1,5)] 5 :=
  combine node6 (move 1 node431)
private theorem node2028 : Cert [(0,0), (0,0), (0,0), (0,1), (0,5)] 4 :=
  combine (point 1) node435
private theorem node2029 : Cert [(0,1), (0,1), (0,1), (0,1), (0,5)] 6 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,5)] 2 0 node2027 node2028
private theorem node2030 : Cert [(0,0), (1,2), (1,2), (1,2), (1,2), (1,6)] 6 :=
  combine (point 1) (move 1 node2029)
private theorem node2031 : Cert [(0,2), (1,2), (1,2), (1,2), (1,2), (1,6)] 7 :=
  ask [(0,2), (1,2), (1,2), (1,2), (1,2), (1,6)] 0 0 (move 1 node2026) node2030
private theorem node2032 : Cert [(0,0), (0,2), (0,2), (0,2), (0,6)] 7 :=
  combine (point 1) node694
private theorem node2033 : Cert [(0,0), (0,0), (0,2), (0,2), (0,2), (0,6)] 7 :=
  combine (point 1) node2032
private theorem node2034 : Cert [(0,2), (0,2), (0,2), (0,2), (0,2), (0,6)] 8 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,2), (0,6)] 1 0 node2031 node2033
private theorem node2035 : Cert [(0,3), (0,3), (0,3), (0,3), (0,3), (0,6)] 9 :=
  ask [(0,3), (0,3), (0,3), (0,3), (0,3), (0,6)] 4 2 node2020 node2034
private theorem node2036 : Cert [(0,3), (0,3), (0,3), (0,3), (0,3), (0,6), (9,14), (9,14), (13,14)] 15 :=
  combine node2035 (move 9 node151)
private theorem node2037 : Cert [(0,3), (0,3), (0,3), (0,3), (0,3), (0,14), (9,14), (9,14), (13,14)] 16 :=
  ask [(0,3), (0,3), (0,3), (0,3), (0,3), (0,14), (9,14), (9,14), (13,14)] 5 6 node2019 node2036
private theorem node2038 : Cert [(0,4), (0,4), (0,4), (0,4), (0,4), (0,14), (9,14), (9,14), (13,14)] 17 :=
  ask [(0,4), (0,4), (0,4), (0,4), (0,4), (0,14), (9,14), (9,14), (13,14)] 4 3 node2018 node2037
private theorem node2039 : Cert [(0,3), (0,3), (0,3), (3,3), (3,3), (3,7), (3,7)] 10 :=
  combine node81 (move 3 node1352)
private theorem node2040 : Cert [(0,2), (0,2), (0,2), (2,2), (2,3), (2,7), (2,7)] 10 :=
  combine node33 (move 2 node1355)
private theorem node2041 : Cert [(0,3), (0,3), (0,3), (2,3), (2,3), (2,7), (2,7)] 11 :=
  ask [(0,3), (0,3), (0,3), (2,3), (2,3), (2,7), (2,7)] 3 2 node2039 node2040
private theorem node2042 : Cert [(0,3), (0,3), (0,3), (2,3), (2,3), (2,7), (2,7), (10,13)] 13 :=
  combine node2041 (move 10 node43)
private theorem node2043 : Cert [(0,3), (0,3), (0,3), (3,3)] 5 :=
  combine node81 (move 3 (point 1))
private theorem node2044 : Cert [(0,3), (0,3), (0,3), (3,3), (3,3)] 5 :=
  combine node2043 (move 3 (point 1))
private theorem node2045 : Cert [(0,2), (0,2), (0,2), (2,2), (2,3)] 5 :=
  combine node739 (move 2 node4)
private theorem node2046 : Cert [(0,3), (0,3), (0,3), (2,3), (2,3)] 6 :=
  ask [(0,3), (0,3), (0,3), (2,3), (2,3)] 3 2 node2044 node2045
private theorem node2047 : Cert [(0,3), (0,3), (0,3), (2,3), (2,3), (4,7), (4,7), (4,9)] 12 :=
  combine node2046 (move 4 node427)
private theorem node2048 : Cert [(0,3), (0,3), (0,3), (2,3), (2,3), (2,3), (5,7), (5,9)] 11 :=
  combine node746 (move 5 node578)
private theorem node2049 : Cert [(0,3), (0,3), (0,3), (2,3), (3,3), (3,3), (3,4), (3,9)] 10 :=
  combine node606 (move 3 node688)
private theorem node2050 : Cert [(0,0), (0,1), (0,2), (0,7)] 6 :=
  combine (point 1) node272
private theorem node2051 : Cert [(0,0), (0,0), (0,1), (0,2), (0,7)] 6 :=
  combine (point 1) node2050
private theorem node2052 : Cert [(0,2), (0,2), (0,2), (2,2), (2,2), (2,3), (2,4), (2,9)] 10 :=
  combine node33 (move 2 node2051)
private theorem node2053 : Cert [(0,3), (0,3), (0,3), (2,3), (2,3), (2,3), (2,4), (2,9)] 11 :=
  ask [(0,3), (0,3), (0,3), (2,3), (2,3), (2,3), (2,4), (2,9)] 4 2 node2049 node2052
private theorem node2054 : Cert [(0,3), (0,3), (0,3), (2,3), (2,3), (2,3), (2,7), (2,9)] 12 :=
  ask [(0,3), (0,3), (0,3), (2,3), (2,3), (2,3), (2,7), (2,9)] 6 4 node2048 node2053
private theorem node2055 : Cert [(0,3), (0,3), (0,3), (2,3), (2,3), (2,7), (2,7), (2,9)] 13 :=
  ask [(0,3), (0,3), (0,3), (2,3), (2,3), (2,7), (2,7), (2,9)] 5 3 node2047 node2054
private theorem node2056 : Cert [(0,3), (0,3), (0,3), (2,3), (2,3), (2,7), (2,7), (2,13)] 14 :=
  ask [(0,3), (0,3), (0,3), (2,3), (2,3), (2,7), (2,7), (2,13)] 7 9 node2042 node2055
private theorem node2057 : Cert [(0,3), (0,3), (0,3), (2,3), (2,3), (2,7), (2,7), (2,13), (13,13)] 14 :=
  combine node2056 (move 13 (point 1))
private theorem node2058 : Cert [(0,3), (0,3), (0,3), (2,3), (2,3), (2,7), (2,7), (9,12)] 13 :=
  combine node2041 (move 9 node43)
private theorem node2059 : Cert [(0,3), (0,3), (0,3), (2,3), (2,3), (4,7), (4,7), (4,8)] 12 :=
  combine node2046 (move 4 node891)
private theorem node2060 : Cert [(0,2), (0,2), (0,2), (2,2), (2,2), (2,2), (2,6)] 7 :=
  combine node33 (move 2 node2021)
private theorem node2061 : Cert [(0,1), (0,1), (0,1), (1,1), (1,2), (1,2), (1,6)] 7 :=
  combine node11 (move 1 node2023)
private theorem node2062 : Cert [(0,2), (0,2), (0,2), (1,2), (1,2), (1,2), (1,6)] 8 :=
  ask [(0,2), (0,2), (0,2), (1,2), (1,2), (1,2), (1,6)] 3 1 node2060 node2061
private theorem node2063 : Cert [(0,2), (0,2), (1,2), (2,2), (2,2), (2,6)] 7 :=
  combine node458 (move 2 node431)
private theorem node2064 : Cert [(0,1), (0,1), (1,1), (1,1), (1,2), (1,6)] 6 :=
  combine node6 (move 1 node435)
private theorem node2065 : Cert [(0,2), (0,2), (1,2), (1,2), (1,2), (1,6)] 8 :=
  ask [(0,2), (0,2), (1,2), (1,2), (1,2), (1,6)] 3 1 node2063 node2064
private theorem node2066 : Cert [(0,3), (2,3), (3,3), (3,3), (3,7)] 6 :=
  combine node46 (move 3 node431)
private theorem node2067 : Cert [(0,2), (2,2), (2,2), (2,3), (2,7)] 6 :=
  combine node29 (move 2 node435)
private theorem node2068 : Cert [(0,3), (2,3), (2,3), (2,3), (2,7)] 7 :=
  ask [(0,3), (2,3), (2,3), (2,3), (2,7)] 2 2 node2066 node2067
private theorem node2069 : Cert [(0,0), (0,3), (2,3), (2,3), (2,3), (2,7)] 7 :=
  combine (point 1) node2068
private theorem node2070 : Cert [(0,3), (0,3), (2,3), (2,3), (2,3), (2,7)] 9 :=
  ask [(0,3), (0,3), (2,3), (2,3), (2,3), (2,7)] 0 0 (move 1 node2065) node2069
private theorem node2071 : Cert [(0,0), (0,3), (0,3), (2,3), (2,3), (2,3), (2,7)] 9 :=
  combine (point 1) node2070
private theorem node2072 : Cert [(0,3), (0,3), (0,3), (2,3), (2,3), (2,3), (2,7)] 10 :=
  ask [(0,3), (0,3), (0,3), (2,3), (2,3), (2,3), (2,7)] 0 0 (move 1 node2062) node2071
private theorem node2073 : Cert [(0,3), (0,3), (0,3), (2,3), (2,3), (2,3), (2,7), (7,8)] 11 :=
  combine node2072 (move 7 node4)
private theorem node2074 : Cert [(0,3), (0,3), (0,3), (2,3), (3,3), (3,3), (3,6), (3,6)] 10 :=
  combine node606 (move 3 node1200)
private theorem node2075 : Cert [(0,0), (0,1), (0,4), (0,4)] 5 :=
  combine (point 1) node494
private theorem node2076 : Cert [(0,0), (0,0), (0,1), (0,4), (0,4)] 5 :=
  combine (point 1) node2075
private theorem node2077 : Cert [(0,2), (0,2), (0,2), (2,2), (2,2), (2,3), (2,6), (2,6)] 9 :=
  combine node33 (move 2 node2076)
private theorem node2078 : Cert [(0,3), (0,3), (0,3), (2,3), (2,3), (2,3), (2,6), (2,6)] 11 :=
  ask [(0,3), (0,3), (0,3), (2,3), (2,3), (2,3), (2,6), (2,6)] 4 2 node2074 node2077
private theorem node2079 : Cert [(0,3), (0,3), (0,3), (2,3), (2,3), (2,3), (2,7), (2,8)] 12 :=
  ask [(0,3), (0,3), (0,3), (2,3), (2,3), (2,3), (2,7), (2,8)] 7 6 node2073 node2078
private theorem node2080 : Cert [(0,3), (0,3), (0,3), (2,3), (2,3), (2,7), (2,7), (2,8)] 13 :=
  ask [(0,3), (0,3), (0,3), (2,3), (2,3), (2,7), (2,7), (2,8)] 5 3 node2059 node2079
private theorem node2081 : Cert [(0,3), (0,3), (0,3), (2,3), (2,3), (2,7), (2,7), (2,12)] 14 :=
  ask [(0,3), (0,3), (0,3), (2,3), (2,3), (2,7), (2,7), (2,12)] 7 8 node2058 node2080
private theorem node2082 : Cert [(0,3), (0,3), (0,3), (2,3), (2,3), (2,7), (2,7), (2,12), (12,12)] 14 :=
  combine node2081 (move 12 (point 1))
private theorem node2083 : Cert [(0,3), (0,3), (0,3), (2,3), (2,3), (2,7), (2,7), (2,13), (12,13)] 15 :=
  ask [(0,3), (0,3), (0,3), (2,3), (2,3), (2,7), (2,7), (2,13), (12,13)] 8 12 node2057 node2082
private theorem node2084 : Cert [(0,4), (3,4), (4,4), (4,4), (4,8), (7,8)] 8 :=
  combine node109 (move 4 node107)
private theorem node2085 : Cert [(0,3), (3,3), (3,3), (3,4), (3,8), (7,8)] 7 :=
  combine node110 (move 3 node1744)
private theorem node2086 : Cert [(0,4), (3,4), (3,4), (3,4), (3,8), (7,8)] 9 :=
  ask [(0,4), (3,4), (3,4), (3,4), (3,8), (7,8)] 2 3 node2084 node2085
private theorem node2087 : Cert [(0,2), (0,2), (3,4), (3,4), (3,8), (7,8)] 9 :=
  combine node31 (move 3 node1363)
private theorem node2088 : Cert [(0,4), (0,4), (3,4), (3,4), (3,8), (7,8)] 10 :=
  ask [(0,4), (0,4), (3,4), (3,4), (3,8), (7,8)] 1 2 node2086 node2087
private theorem node2089 : Cert [(0,4), (0,4), (3,4), (3,4), (3,8), (7,8), (11,14), (13,14)] 13 :=
  combine node2088 (move 11 node46)
private theorem node2090 : Cert [(0,4), (0,4), (3,4), (3,4), (6,8), (7,8), (7,10)] 11 :=
  combine node503 (move 6 node420)
private theorem node2091 : Cert [(0,4), (3,4), (4,4), (4,4), (4,5)] 5 :=
  combine node109 (move 4 node4)
private theorem node2092 : Cert [(0,3), (3,3), (3,3), (3,4), (3,5)] 5 :=
  combine node110 (move 3 node66)
private theorem node2093 : Cert [(0,4), (3,4), (3,4), (3,4), (3,5)] 6 :=
  ask [(0,4), (3,4), (3,4), (3,4), (3,5)] 2 3 node2091 node2092
private theorem node2094 : Cert [(0,2), (0,2), (3,4), (3,4), (3,5)] 6 :=
  combine node31 (move 3 node60)
private theorem node2095 : Cert [(0,4), (0,4), (3,4), (3,4), (3,5)] 7 :=
  ask [(0,4), (0,4), (3,4), (3,4), (3,5)] 1 2 node2093 node2094
private theorem node2096 : Cert [(0,4), (0,4), (3,4), (3,4), (3,5), (7,8), (7,10)] 10 :=
  combine node2095 (move 7 node557)
private theorem node2097 : Cert [(0,4), (0,4), (3,4), (3,4), (3,8), (7,8), (7,10)] 12 :=
  ask [(0,4), (0,4), (3,4), (3,4), (3,8), (7,8), (7,10)] 4 5 node2090 node2096
private theorem node2098 : Cert [(0,4), (0,4), (3,4), (3,4), (3,8), (7,8), (7,10), (13,14)] 13 :=
  combine node2097 (move 13 node4)
private theorem node2099 : Cert [(0,4), (0,4), (3,4), (3,4), (3,8), (7,8), (7,14), (13,14)] 14 :=
  ask [(0,4), (0,4), (3,4), (3,4), (3,8), (7,8), (7,14), (13,14)] 6 10 node2089 node2098
private theorem node2100 : Cert [(0,4), (0,4), (3,4), (3,4), (3,6), (3,6), (10,14), (13,14)] 13 :=
  combine node1460 (move 10 node107)
private theorem node2101 : Cert [(0,0), (0,2), (0,2), (0,5)] 6 :=
  combine (point 1) node937
private theorem node2102 : Cert [(0,0), (0,0), (0,2), (0,2), (0,5)] 6 :=
  combine (point 1) node2101
private theorem node2103 : Cert [(0,2), (1,2), (2,2), (2,2), (2,4), (2,4), (2,7)] 9 :=
  combine node21 (move 2 node2102)
private theorem node2104 : Cert [(0,1), (0,3), (0,3), (5,6)] 6 :=
  combine node887 (move 5 node4)
private theorem node2105 : Cert [(0,1), (0,3), (0,3), (0,6)] 8 :=
  ask [(0,1), (0,3), (0,3), (0,6)] 3 4 node2104 node893
private theorem node2106 : Cert [(0,0), (0,1), (0,3), (0,3), (0,6)] 8 :=
  combine (point 1) node2105
private theorem node2107 : Cert [(0,0), (0,0), (0,1), (0,3), (0,3), (0,6)] 8 :=
  combine (point 1) node2106
private theorem node2108 : Cert [(0,1), (1,1), (1,1), (1,2), (1,4), (1,4), (1,7)] 9 :=
  combine node4 (move 1 node2107)
private theorem node2109 : Cert [(0,2), (1,2), (1,2), (1,2), (1,4), (1,4), (1,7)] 10 :=
  ask [(0,2), (1,2), (1,2), (1,2), (1,4), (1,4), (1,7)] 2 1 node2103 node2108
private theorem node2110 : Cert [(0,1), (1,1), (1,1), (1,3), (1,3), (1,6)] 7 :=
  combine node4 (move 1 node2102)
private theorem node2111 : Cert [(0,1), (0,1), (0,1), (0,3), (0,3), (0,6)] 9 :=
  ask [(0,1), (0,1), (0,1), (0,3), (0,3), (0,6)] 1 0 node2110 node2107
private theorem node2112 : Cert [(0,1), (3,4), (3,4), (3,4), (3,6), (3,6), (3,9)] 10 :=
  combine node4 (move 3 node2111)
private theorem node2113 : Cert [(0,4), (3,4), (3,4), (3,4), (3,6), (3,6), (3,9)] 11 :=
  ask [(0,4), (3,4), (3,4), (3,4), (3,6), (3,6), (3,9)] 0 1 (move 2 node2109) node2112
private theorem node2114 : Cert [(0,1), (1,1), (1,3), (1,3), (1,6)] 7 :=
  combine node4 (move 1 node2101)
private theorem node2115 : Cert [(0,0), (0,3), (0,3), (0,6)] 7 :=
  combine (point 1) node941
private theorem node2116 : Cert [(0,0), (0,0), (0,3), (0,3), (0,6)] 7 :=
  combine (point 1) node2115
private theorem node2117 : Cert [(0,1), (0,1), (0,3), (0,3), (0,6)] 8 :=
  ask [(0,1), (0,1), (0,3), (0,3), (0,6)] 1 0 node2114 node2116
private theorem node2118 : Cert [(0,2), (0,2), (3,4), (3,4), (3,6), (3,6), (3,9)] 11 :=
  combine node31 (move 3 node2117)
private theorem node2119 : Cert [(0,4), (0,4), (3,4), (3,4), (3,6), (3,6), (3,9)] 12 :=
  ask [(0,4), (0,4), (3,4), (3,4), (3,6), (3,6), (3,9)] 1 2 node2113 node2118
private theorem node2120 : Cert [(0,4), (0,4), (3,4), (3,4), (3,6), (3,6), (3,9), (13,14)] 13 :=
  combine node2119 (move 13 node4)
private theorem node2121 : Cert [(0,4), (0,4), (3,4), (3,4), (3,6), (3,6), (3,14), (13,14)] 14 :=
  ask [(0,4), (0,4), (3,4), (3,4), (3,6), (3,6), (3,14), (13,14)] 6 9 node2100 node2120
private theorem node2122 : Cert [(0,4), (0,4), (3,4), (3,4), (3,8), (3,8), (3,14), (13,14)] 15 :=
  ask [(0,4), (0,4), (3,4), (3,4), (3,8), (3,8), (3,14), (13,14)] 5 6 node2099 node2121
private theorem node2123 : Cert [(0,0), (0,4), (0,4), (3,4), (3,4), (3,8), (3,8), (3,14), (13,14)] 15 :=
  combine (point 1) node2122
private theorem node2124 : Cert [(0,4), (0,4), (0,4), (3,4), (3,4), (3,8), (3,8), (3,14), (13,14)] 16 :=
  ask [(0,4), (0,4), (0,4), (3,4), (3,4), (3,8), (3,8), (3,14), (13,14)] 0 0 (move 1 node2083) node2123
private theorem node2125 : Cert [(0,2), (0,6), (0,6)] 7 :=
  ask [(0,2), (0,6), (0,6)] 2 4 node1058 node1202
private theorem node2126 : Cert [(0,2), (0,6), (0,6), (9,12)] 9 :=
  combine node2125 (move 9 node43)
private theorem node2127 : Cert [(0,6), (4,6), (7,8)] 6 :=
  combine node127 (move 7 node4)
private theorem node2128 : Cert [(0,6), (4,6), (4,8)] 7 :=
  ask [(0,6), (4,6), (4,8)] 2 6 node2127 node132
private theorem node2129 : Cert [(0,6), (0,6), (0,8)] 8 :=
  ask [(0,6), (0,6), (0,8)] 1 3 node2128 node1677
private theorem node2130 : Cert [(0,0), (0,6), (0,6), (0,8)] 8 :=
  combine (point 1) node2129
private theorem node2131 : Cert [(0,2), (0,6), (0,6), (0,8)] 9 :=
  ask [(0,2), (0,6), (0,6), (0,8)] 0 0 (move 1 node1882) node2130
private theorem node2132 : Cert [(0,2), (0,6), (0,6), (0,12)] 10 :=
  ask [(0,2), (0,6), (0,6), (0,12)] 3 8 node2126 node2131
private theorem node2133 : Cert [(0,0), (0,2), (0,6), (0,6), (0,12)] 10 :=
  combine (point 1) node2132
private theorem node2134 : Cert [(0,2), (0,2), (0,2), (2,2), (2,4), (2,8), (2,8), (2,14)] 14 :=
  combine node33 (move 2 node2133)
private theorem node2135 : Cert [(0,1), (0,1), (0,1), (0,1), (3,4)] 4 :=
  combine node76 (move 3 node4)
private theorem node2136 : Cert [(0,1), (0,1), (0,1), (0,1), (0,4)] 5 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,4)] 4 2 node2135 node70
private theorem node2137 : Cert [(0,4), (0,4), (7,10)] 7 :=
  combine node155 (move 7 node43)
private theorem node2138 : Cert [(0,4), (3,4), (3,6)] 6 :=
  ask [(0,4), (3,4), (3,6)] 1 3 node247 node1297
private theorem node2139 : Cert [(0,4), (0,4), (0,6)] 7 :=
  ask [(0,4), (0,4), (0,6)] 1 2 node2138 node444
private theorem node2140 : Cert [(0,4), (0,4), (0,10)] 8 :=
  ask [(0,4), (0,4), (0,10)] 2 6 node2137 node2139
private theorem node2141 : Cert [(0,1), (0,1), (0,1), (0,1), (0,4), (4,8), (4,8), (4,14)] 13 :=
  combine node2136 (move 4 node2140)
private theorem node2142 : Cert [(0,0), (0,0), (0,2), (0,2), (0,7)] 6 :=
  combine (point 1) node697
private theorem node2143 : Cert [(0,1), (0,1), (1,1), (1,1), (1,3), (1,3), (1,8)] 8 :=
  combine node6 (move 1 node2142)
private theorem node2144 : Cert [(0,0), (0,1), (0,3), (0,3), (0,8)] 8 :=
  combine (point 1) node1331
private theorem node2145 : Cert [(0,0), (0,0), (0,1), (0,3), (0,3), (0,8)] 8 :=
  combine (point 1) node2144
private theorem node2146 : Cert [(0,0), (0,0), (0,0), (0,1), (0,3), (0,3), (0,8)] 8 :=
  combine (point 1) node2145
private theorem node2147 : Cert [(0,1), (0,1), (0,1), (0,1), (0,3), (0,3), (0,8)] 9 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,3), (0,3), (0,8)] 2 0 node2143 node2146
private theorem node2148 : Cert [(0,1), (0,1), (0,1), (0,1), (0,3), (0,3), (0,8), (10,14)] 12 :=
  combine node2147 (move 10 node105)
private theorem node2149 : Cert [(0,1), (0,1), (3,6), (3,7)] 6 :=
  combine node6 (move 3 node832)
private theorem node2150 : Cert [(0,1), (0,1), (0,6), (0,7)] 7 :=
  ask [(0,1), (0,1), (0,6), (0,7)] 2 2 node2149 node1217
private theorem node2151 : Cert [(0,4), (4,5)] 4 :=
  combine node105 (move 4 node4)
private theorem node2152 : Cert [(0,4), (0,5)] 5 :=
  ask [(0,4), (0,5)] 1 3 node2151 node79
private theorem node2153 : Cert [(0,2), (3,7), (3,8)] 7 :=
  combine node29 (move 3 node2152)
private theorem node2154 : Cert [(0,2), (0,7), (0,8)] 8 :=
  ask [(0,2), (0,7), (0,8)] 1 2 node2153 node1225
private theorem node2155 : Cert [(0,0), (0,2), (0,7), (0,8)] 8 :=
  combine (point 1) node2154
private theorem node2156 : Cert [(0,2), (0,2), (0,7), (0,8)] 9 :=
  ask [(0,2), (0,2), (0,7), (0,8)] 0 0 (move 1 node2150) node2155
private theorem node2157 : Cert [(0,0), (0,2), (0,2), (0,7), (0,8)] 9 :=
  combine (point 1) node2156
private theorem node2158 : Cert [(0,0), (0,0), (0,2), (0,2), (0,7), (0,8)] 9 :=
  combine (point 1) node2157
private theorem node2159 : Cert [(0,1), (0,1), (1,1), (1,1), (1,3), (1,3), (1,8), (1,9)] 11 :=
  combine node6 (move 1 node2158)
private theorem node2160 : Cert [(0,3), (2,4)] 4 :=
  ask [(0,3), (2,4)] 0 1 (move 2 node66) node169
private theorem node2161 : Cert [(0,1), (0,3), (0,3), (5,8), (7,9)] 9 :=
  combine node887 (move 5 node2160)
private theorem node2162 : Cert [(0,1), (0,3), (0,3), (0,4), (7,9)] 9 :=
  combine node893 (move 7 node29)
private theorem node2163 : Cert [(0,1), (0,3), (0,3), (0,8), (7,9)] 10 :=
  ask [(0,1), (0,3), (0,3), (0,8), (7,9)] 3 4 node2161 node2162
private theorem node2164 : Cert [(0,0), (0,2), (0,2), (0,5), (0,5)] 7 :=
  combine (point 1) node438
private theorem node2165 : Cert [(0,0), (0,3), (0,3), (0,6), (0,6)] 8 :=
  combine (point 1) node447
private theorem node2166 : Cert [(0,1), (0,3), (0,3), (0,6), (0,6)] 9 :=
  ask [(0,1), (0,3), (0,3), (0,6), (0,6)] 0 0 (move 1 node2164) node2165
private theorem node2167 : Cert [(0,1), (0,3), (0,3), (0,8), (0,9)] 11 :=
  ask [(0,1), (0,3), (0,3), (0,8), (0,9)] 4 6 node2163 node2166
private theorem node2168 : Cert [(0,0), (0,1), (0,3), (0,3), (0,8), (0,9)] 11 :=
  combine (point 1) node2167
private theorem node2169 : Cert [(0,0), (0,0), (0,1), (0,3), (0,3), (0,8), (0,9)] 11 :=
  combine (point 1) node2168
private theorem node2170 : Cert [(0,0), (0,0), (0,0), (0,1), (0,3), (0,3), (0,8), (0,9)] 11 :=
  combine (point 1) node2169
private theorem node2171 : Cert [(0,1), (0,1), (0,1), (0,1), (0,3), (0,3), (0,8), (0,9)] 12 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,3), (0,3), (0,8), (0,9)] 2 0 node2159 node2170
private theorem node2172 : Cert [(0,1), (0,1), (0,1), (0,1), (0,3), (0,3), (0,8), (0,14)] 13 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,3), (0,3), (0,8), (0,14)] 7 9 node2148 node2171
private theorem node2173 : Cert [(0,1), (0,1), (0,1), (0,1), (0,4), (0,8), (0,8), (0,14)] 14 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,4), (0,8), (0,8), (0,14)] 5 3 node2141 node2172
private theorem node2174 : Cert [(0,2), (0,2), (0,2), (0,2), (0,4), (0,8), (0,8), (0,14)] 15 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,4), (0,8), (0,8), (0,14)] 3 1 node2134 node2173
private theorem node2175 : Cert [(0,2), (0,2), (0,2), (0,2), (0,4), (0,8), (0,8), (0,14), (14,14)] 15 :=
  combine node2174 (move 14 (point 1))
private theorem node2176 : Cert [(0,2), (0,2), (0,2), (0,2), (3,4), (3,8), (7,8)] 10 :=
  combine node77 (move 3 node1744)
private theorem node2177 : Cert [(0,2), (0,2), (0,2), (0,2), (0,2), (5,8), (7,8)] 8 :=
  combine node36 (move 5 node46)
private theorem node2178 : Cert [(0,2), (0,2), (2,2), (2,4)] 5 :=
  combine node31 (move 2 node30)
private theorem node2179 : Cert [(0,2), (0,2), (0,2), (0,4)] 6 :=
  ask [(0,2), (0,2), (0,2), (0,4)] 2 1 node2178 node844
private theorem node2180 : Cert [(0,0), (0,2), (0,2), (0,2), (0,4)] 6 :=
  combine (point 1) node2179
private theorem node2181 : Cert [(0,0), (0,0), (0,2), (0,2), (0,2), (0,4)] 6 :=
  combine (point 1) node2180
private theorem node2182 : Cert [(0,2), (0,2), (0,2), (0,2), (0,2), (0,4)] 7 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,2), (0,4)] 1 0 node630 node2181
private theorem node2183 : Cert [(0,2), (0,2), (0,2), (0,2), (0,2), (0,4), (7,8)] 8 :=
  combine node2182 (move 7 node4)
private theorem node2184 : Cert [(0,2), (0,2), (0,2), (0,2), (0,2), (0,8), (7,8)] 9 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,2), (0,8), (7,8)] 5 4 node2177 node2183
private theorem node2185 : Cert [(0,2), (0,2), (0,2), (0,2), (0,4), (0,8), (7,8)] 11 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,4), (0,8), (7,8)] 4 2 node2176 node2184
private theorem node2186 : Cert [(0,2), (1,2), (2,2), (2,2), (2,4)] 5 :=
  combine node21 (move 2 node59)
private theorem node2187 : Cert [(0,1), (1,1), (1,1), (1,2), (1,4)] 4 :=
  combine node4 (move 1 node559)
private theorem node2188 : Cert [(0,2), (1,2), (1,2), (1,2), (1,4)] 6 :=
  ask [(0,2), (1,2), (1,2), (1,2), (1,4)] 2 1 node2186 node2187
private theorem node2189 : Cert [(0,0), (0,2), (0,2), (0,4)] 5 :=
  combine (point 1) node643
private theorem node2190 : Cert [(0,0), (0,0), (0,2), (0,2), (0,4)] 5 :=
  combine (point 1) node2189
private theorem node2191 : Cert [(0,2), (0,2), (0,2), (0,2), (0,4)] 7 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,4)] 1 0 node2188 node2190
private theorem node2192 : Cert [(0,2), (0,2), (0,2), (0,2), (0,4), (4,6), (4,6)] 10 :=
  combine node2191 (move 4 node31)
private theorem node2193 : Cert [(0,0), (0,1), (0,1), (0,4)] 4 :=
  combine (point 1) node493
private theorem node2194 : Cert [(0,0), (0,0), (0,1), (0,1), (0,4)] 4 :=
  combine (point 1) node2193
private theorem node2195 : Cert [(0,1), (0,1), (1,1), (1,1), (1,2), (1,2), (1,5)] 6 :=
  combine node6 (move 1 node2194)
private theorem node2196 : Cert [(0,0), (0,1), (0,2), (0,2), (0,5)] 6 :=
  combine (point 1) node867
private theorem node2197 : Cert [(0,0), (0,0), (0,1), (0,2), (0,2), (0,5)] 6 :=
  combine (point 1) node2196
private theorem node2198 : Cert [(0,0), (0,0), (0,0), (0,1), (0,2), (0,2), (0,5)] 6 :=
  combine (point 1) node2197
private theorem node2199 : Cert [(0,1), (0,1), (0,1), (0,1), (0,2), (0,2), (0,5)] 7 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,2), (0,2), (0,5)] 2 0 node2195 node2198
private theorem node2200 : Cert [(0,1), (0,1), (0,1), (0,2)] 4 :=
  ask [(0,1), (0,1), (0,1), (0,2)] 1 0 node413 node68
private theorem node2201 : Cert [(0,1), (0,1), (0,1), (0,2), (2,2), (2,5)] 6 :=
  combine node2200 (move 2 node78)
private theorem node2202 : Cert [(0,1), (0,1), (0,1), (0,2), (0,2), (0,5)] 7 :=
  ask [(0,1), (0,1), (0,1), (0,2), (0,2), (0,5)] 4 1 node2201 node2026
private theorem node2203 : Cert [(0,0), (1,2), (1,2), (1,2), (1,3), (1,3), (1,6)] 7 :=
  combine (point 1) (move 1 node2202)
private theorem node2204 : Cert [(0,2), (1,2), (1,2), (1,2), (1,3), (1,3), (1,6)] 8 :=
  ask [(0,2), (1,2), (1,2), (1,2), (1,3), (1,3), (1,6)] 0 0 (move 1 node2199) node2203
private theorem node2205 : Cert [(0,2), (0,2), (2,3), (2,3), (2,6)] 7 :=
  combine node31 (move 2 node493)
private theorem node2206 : Cert [(0,1), (0,1), (0,1), (2,3), (2,6)] 6 :=
  combine node11 (move 2 node574)
private theorem node2207 : Cert [(0,1), (0,1), (0,1), (0,1), (4,6)] 5 :=
  combine node76 (move 4 node29)
private theorem node2208 : Cert [(0,1), (0,1), (0,1), (0,1), (0,6)] 6 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,6)] 4 3 node2207 node628
private theorem node2209 : Cert [(0,1), (0,1), (0,1), (0,3), (0,6)] 7 :=
  ask [(0,1), (0,1), (0,1), (0,3), (0,6)] 3 1 node2206 node2208
private theorem node2210 : Cert [(0,2), (0,2), (0,3), (0,3), (0,6)] 8 :=
  ask [(0,2), (0,2), (0,3), (0,3), (0,6)] 2 1 node2205 node2209
private theorem node2211 : Cert [(0,0), (0,2), (0,2), (0,3), (0,3), (0,6)] 8 :=
  combine (point 1) node2210
private theorem node2212 : Cert [(0,0), (0,0), (0,2), (0,2), (0,3), (0,3), (0,6)] 8 :=
  combine (point 1) node2211
private theorem node2213 : Cert [(0,2), (0,2), (0,2), (0,2), (0,3), (0,3), (0,6)] 9 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,3), (0,3), (0,6)] 1 0 node2204 node2212
private theorem node2214 : Cert [(0,2), (0,2), (0,2), (0,2), (0,4), (0,6), (0,6)] 11 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,4), (0,6), (0,6)] 5 3 node2192 node2213
private theorem node2215 : Cert [(0,2), (0,2), (0,2), (0,2), (0,4), (0,8), (0,8)] 12 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,4), (0,8), (0,8)] 6 6 node2185 node2214
private theorem node2216 : Cert [(0,2), (0,2), (0,2), (0,2), (0,4), (0,8), (0,8), (10,13)] 14 :=
  combine node2215 (move 10 node43)
private theorem node2217 : Cert [(0,2), (0,2), (0,2), (0,2), (0,4), (0,8), (0,8), (8,9)] 13 :=
  combine node2215 (move 8 node4)
private theorem node2218 : Cert [(0,1), (0,4), (0,4), (0,4)] 7 :=
  ask [(0,1), (0,4), (0,4), (0,4)] 0 0 (move 1 node82) node482
private theorem node2219 : Cert [(0,2), (0,5), (0,5), (0,5)] 8 :=
  ask [(0,2), (0,5), (0,5), (0,5)] 0 0 (move 1 node2218) node486
private theorem node2220 : Cert [(0,0), (0,2), (0,5), (0,5), (0,5)] 8 :=
  combine (point 1) node2219
private theorem node2221 : Cert [(0,2), (0,2), (0,2), (2,2), (2,4), (2,7), (2,7), (2,7)] 12 :=
  combine node33 (move 2 node2220)
private theorem node2222 : Cert [(0,1), (0,1), (0,1), (0,1), (2,4), (2,7), (2,7), (2,7)] 11 :=
  combine node76 (move 2 node2219)
private theorem node2223 : Cert [(0,0), (0,0), (0,0), (0,6), (0,6), (0,6)] 7 :=
  combine (point 1) node1901
private theorem node2224 : Cert [(0,1), (0,1), (1,1), (1,1), (1,1), (1,7), (1,7), (1,7)] 9 :=
  combine node6 (move 1 node2223)
private theorem node2225 : Cert [(0,0), (0,1), (0,1), (0,7), (0,7), (0,7)] 9 :=
  combine (point 1) node1920
private theorem node2226 : Cert [(0,0), (0,0), (0,1), (0,1), (0,7), (0,7), (0,7)] 9 :=
  combine (point 1) node2225
private theorem node2227 : Cert [(0,0), (0,0), (0,0), (0,1), (0,1), (0,7), (0,7), (0,7)] 9 :=
  combine (point 1) node2226
private theorem node2228 : Cert [(0,1), (0,1), (0,1), (0,1), (0,1), (0,7), (0,7), (0,7)] 10 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,1), (0,7), (0,7), (0,7)] 2 0 node2224 node2227
private theorem node2229 : Cert [(0,1), (0,1), (0,1), (0,1), (0,4), (0,7), (0,7), (0,7)] 12 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,4), (0,7), (0,7), (0,7)] 4 1 node2222 node2228
private theorem node2230 : Cert [(0,2), (0,2), (0,2), (0,2), (0,4), (0,7), (0,7), (0,7)] 13 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,4), (0,7), (0,7), (0,7)] 3 1 node2221 node2229
private theorem node2231 : Cert [(0,2), (0,2), (0,2), (0,2), (0,4), (0,8), (0,8), (0,9)] 14 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,4), (0,8), (0,8), (0,9)] 7 7 node2217 node2230
private theorem node2232 : Cert [(0,2), (0,2), (0,2), (0,2), (0,4), (0,8), (0,8), (0,13)] 15 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,4), (0,8), (0,8), (0,13)] 7 9 node2216 node2231
private theorem node2233 : Cert [(0,2), (0,2), (0,2), (0,2), (0,4), (0,8), (0,8), (0,13), (13,13)] 15 :=
  combine node2232 (move 13 (point 1))
private theorem node2234 : Cert [(0,2), (0,2), (0,2), (0,2), (0,4), (0,8), (0,8), (0,14), (13,14)] 16 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,4), (0,8), (0,8), (0,14), (13,14)] 8 13 node2175 node2233
private theorem node2235 : Cert [(0,4), (0,4), (0,4), (0,4), (0,4), (0,8), (0,8), (0,14), (13,14)] 17 :=
  ask [(0,4), (0,4), (0,4), (0,4), (0,4), (0,8), (0,8), (0,14), (13,14)] 3 2 node2124 node2234
private theorem node2236 : Cert [(0,4), (0,4), (0,4), (0,4), (0,4), (0,14), (0,14), (0,14), (13,14)] 18 :=
  ask [(0,4), (0,4), (0,4), (0,4), (0,4), (0,14), (0,14), (0,14), (13,14)] 6 8 node2038 node2235
private theorem node2237 : Cert [(0,4), (3,4), (4,4), (4,5)] 5 :=
  combine node108 (move 4 node4)
private theorem node2238 : Cert [(0,5), (3,5), (4,5), (4,5)] 6 :=
  ask [(0,5), (3,5), (4,5), (4,5)] 2 4 node1619 node2237
private theorem node2239 : Cert [(0,4), (8,10), (9,10), (9,10)] 6 :=
  combine node105 (move 8 node129)
private theorem node2240 : Cert [(0,10), (8,10), (9,10), (9,10)] 7 :=
  ask [(0,10), (8,10), (9,10), (9,10)] 0 4 (move 5 node2238) node2239
private theorem node2241 : Cert [(0,3), (0,3), (0,3), (3,3), (3,13), (11,13), (12,13), (12,13)] 12 :=
  combine node2043 (move 3 node2240)
private theorem node2242 : Cert [(0,2), (0,2), (0,2), (0,2), (7,13), (11,13), (12,13), (12,13)] 11 :=
  combine node77 (move 7 node916)
private theorem node2243 : Cert [(0,2), (0,2), (0,2), (0,2), (4,6)] 7 :=
  combine node77 (move 4 node29)
private theorem node2244 : Cert [(0,2), (0,2), (0,2), (0,2), (0,6)] 8 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,6)] 4 3 node2243 node1094
private theorem node2245 : Cert [(0,2), (0,2), (0,2), (0,2), (0,6), (11,13), (12,13), (12,13)] 11 :=
  combine node2244 (move 11 node129)
private theorem node2246 : Cert [(0,2), (0,2), (0,2), (0,2), (0,13), (11,13), (12,13), (12,13)] 12 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,13), (11,13), (12,13), (12,13)] 4 6 node2242 node2245
private theorem node2247 : Cert [(0,3), (0,3), (0,3), (0,3), (0,13), (11,13), (12,13), (12,13)] 13 :=
  ask [(0,3), (0,3), (0,3), (0,3), (0,13), (11,13), (12,13), (12,13)] 3 2 node2241 node2246
private theorem node2248 : Cert [(0,3), (0,3), (0,3), (0,3), (6,10), (8,10)] 10 :=
  combine node83 (move 6 node170)
private theorem node2249 : Cert [(0,3), (0,3), (0,3), (3,3), (3,5)] 7 :=
  combine node81 (move 3 node30)
private theorem node2250 : Cert [(0,2), (0,2), (0,2), (0,2), (4,5)] 6 :=
  combine node77 (move 4 node4)
private theorem node2251 : Cert [(0,2), (0,2), (0,2), (0,2), (0,5)] 7 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,5)] 4 3 node2250 node1094
private theorem node2252 : Cert [(0,3), (0,3), (0,3), (0,3), (0,5)] 8 :=
  ask [(0,3), (0,3), (0,3), (0,3), (0,5)] 3 2 node2249 node2251
private theorem node2253 : Cert [(0,3), (0,3), (0,3), (0,3), (0,5), (8,10)] 10 :=
  combine node2252 (move 8 node29)
private theorem node2254 : Cert [(0,3), (0,3), (0,3), (0,3), (0,10), (8,10)] 11 :=
  ask [(0,3), (0,3), (0,3), (0,3), (0,10), (8,10)] 4 5 node2248 node2253
private theorem node2255 : Cert [(0,3), (0,3), (0,3), (0,3), (0,10), (8,10), (12,13), (12,13)] 13 :=
  combine node2254 (move 12 node6)
private theorem node2256 : Cert [(0,3), (0,3), (0,3), (0,3), (0,13), (8,13), (12,13), (12,13)] 14 :=
  ask [(0,3), (0,3), (0,3), (0,3), (0,13), (8,13), (12,13), (12,13)] 5 10 node2247 node2255
private theorem node2257 : Cert [(0,0), (0,8), (5,8), (5,8)] 7 :=
  combine (point 1) node1494
private theorem node2258 : Cert [(0,3), (0,3), (0,3), (3,3), (3,11), (8,11), (8,11)] 12 :=
  combine node81 (move 3 node2257)
private theorem node2259 : Cert [(0,2), (0,2), (0,2), (0,2), (6,11), (8,11), (8,11)] 11 :=
  combine node77 (move 6 node103)
private theorem node2260 : Cert [(0,2), (0,2), (0,2), (0,2), (0,5), (8,11), (8,11)] 11 :=
  combine node2251 (move 8 node79)
private theorem node2261 : Cert [(0,2), (0,2), (0,2), (0,2), (0,11), (8,11), (8,11)] 12 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,11), (8,11), (8,11)] 4 5 node2259 node2260
private theorem node2262 : Cert [(0,3), (0,3), (0,3), (0,3), (0,11), (8,11), (8,11)] 13 :=
  ask [(0,3), (0,3), (0,3), (0,3), (0,11), (8,11), (8,11)] 3 2 node2258 node2261
private theorem node2263 : Cert [(0,3), (0,3), (0,3), (0,3), (0,11), (8,11), (8,11), (12,13)] 14 :=
  combine node2262 (move 12 node4)
private theorem node2264 : Cert [(0,3), (0,3), (0,3), (0,3), (0,13), (8,13), (8,13), (12,13)] 15 :=
  ask [(0,3), (0,3), (0,3), (0,3), (0,13), (8,13), (8,13), (12,13)] 6 11 node2256 node2263
private theorem node2265 : Cert [(0,4), (0,4), (0,4), (8,14), (12,14), (13,14), (13,14)] 12 :=
  combine node233 (move 8 node916)
private theorem node2266 : Cert [(0,3), (0,3), (0,3), (0,6)] 8 :=
  ask [(0,3), (0,3), (0,3), (0,6)] 0 0 (move 1 node437) node2115
private theorem node2267 : Cert [(0,4), (0,4), (0,7)] 7 :=
  ask [(0,4), (0,4), (0,7)] 1 2 node798 node696
private theorem node2268 : Cert [(0,0), (0,4), (0,4), (0,7)] 7 :=
  combine (point 1) node2267
private theorem node2269 : Cert [(0,4), (0,4), (0,4), (0,7)] 9 :=
  ask [(0,4), (0,4), (0,4), (0,7)] 0 0 (move 1 node2266) node2268
private theorem node2270 : Cert [(0,4), (0,4), (0,4), (0,7), (12,14), (13,14), (13,14)] 12 :=
  combine node2269 (move 12 node129)
private theorem node2271 : Cert [(0,4), (0,4), (0,4), (0,14), (12,14), (13,14), (13,14)] 13 :=
  ask [(0,4), (0,4), (0,4), (0,14), (12,14), (13,14), (13,14)] 3 7 node2265 node2270
private theorem node2272 : Cert [(0,4), (0,4), (0,4), (7,11), (9,11)] 10 :=
  combine node233 (move 7 node170)
private theorem node2273 : Cert [(0,4), (0,4), (0,4), (0,6)] 8 :=
  ask [(0,4), (0,4), (0,4), (0,6)] 3 4 node505 node483
private theorem node2274 : Cert [(0,4), (0,4), (0,4), (0,6), (9,11)] 10 :=
  combine node2273 (move 9 node29)
private theorem node2275 : Cert [(0,4), (0,4), (0,4), (0,11), (9,11)] 11 :=
  ask [(0,4), (0,4), (0,4), (0,11), (9,11)] 3 6 node2272 node2274
private theorem node2276 : Cert [(0,4), (0,4), (0,4), (0,11), (9,11), (13,14), (13,14)] 13 :=
  combine node2275 (move 13 node6)
private theorem node2277 : Cert [(0,4), (0,4), (0,4), (0,14), (9,14), (13,14), (13,14)] 14 :=
  ask [(0,4), (0,4), (0,4), (0,14), (9,14), (13,14), (13,14)] 4 11 node2271 node2276
private theorem node2278 : Cert [(0,4), (0,4), (0,4), (7,12), (9,12), (9,12)] 12 :=
  combine node233 (move 7 node103)
private theorem node2279 : Cert [(0,4), (0,4), (0,4), (0,6), (9,12), (9,12)] 12 :=
  combine node2273 (move 9 node79)
private theorem node2280 : Cert [(0,4), (0,4), (0,4), (0,12), (9,12), (9,12)] 13 :=
  ask [(0,4), (0,4), (0,4), (0,12), (9,12), (9,12)] 3 6 node2278 node2279
private theorem node2281 : Cert [(0,4), (0,4), (0,4), (0,12), (9,12), (9,12), (13,14)] 14 :=
  combine node2280 (move 13 node4)
private theorem node2282 : Cert [(0,4), (0,4), (0,4), (0,14), (9,14), (9,14), (13,14)] 15 :=
  ask [(0,4), (0,4), (0,4), (0,14), (9,14), (9,14), (13,14)] 5 12 node2277 node2281
private theorem node2283 : Cert [(0,0), (0,4), (0,4), (0,4), (0,14), (9,14), (9,14), (13,14)] 15 :=
  combine (point 1) node2282
private theorem node2284 : Cert [(0,4), (0,4), (0,4), (0,4), (0,14), (9,14), (9,14), (13,14)] 16 :=
  ask [(0,4), (0,4), (0,4), (0,4), (0,14), (9,14), (9,14), (13,14)] 0 0 (move 1 node2264) node2283
private theorem node2285 : Cert [(0,3), (0,3), (0,3), (0,3), (4,7), (4,7), (4,13)] 13 :=
  combine node83 (move 4 node1231)
private theorem node2286 : Cert [(0,3), (0,3), (0,3), (0,3), (0,3), (5,7), (5,13)] 12 :=
  combine node91 (move 5 node1223)
private theorem node2287 : Cert [(0,0), (0,9)] 4 :=
  combine (point 1) node1637
private theorem node2288 : Cert [(0,0), (0,10)] 4 :=
  combine (point 1) node1635
private theorem node2289 : Cert [(0,1), (0,10)] 5 :=
  ask [(0,1), (0,10)] 0 0 (move 1 node2287) node2288
private theorem node2290 : Cert [(0,0), (0,1), (0,10)] 5 :=
  combine (point 1) node2289
private theorem node2291 : Cert [(0,3), (0,3), (0,3), (0,3), (3,3), (3,4), (3,13)] 11 :=
  combine node83 (move 3 node2290)
private theorem node2292 : Cert [(0,2), (1,2), (1,2), (1,2), (1,2), (1,4), (8,13)] 9 :=
  combine node630 (move 8 node136)
private theorem node2293 : Cert [(0,0), (0,0), (0,0), (0,2), (0,5)] 5 :=
  combine (point 1) node1398
private theorem node2294 : Cert [(0,1), (0,1), (1,1), (1,1), (1,1), (1,3), (1,6)] 7 :=
  combine node6 (move 1 node2293)
private theorem node2295 : Cert [(0,1), (0,1), (2,3), (2,6)] 6 :=
  combine node6 (move 2 node574)
private theorem node2296 : Cert [(0,1), (0,1), (0,3), (0,6)] 7 :=
  ask [(0,1), (0,1), (0,3), (0,6)] 2 1 node2295 node689
private theorem node2297 : Cert [(0,0), (0,1), (0,1), (0,3), (0,6)] 7 :=
  combine (point 1) node2296
private theorem node2298 : Cert [(0,0), (0,0), (0,1), (0,1), (0,3), (0,6)] 7 :=
  combine (point 1) node2297
private theorem node2299 : Cert [(0,0), (0,0), (0,0), (0,1), (0,1), (0,3), (0,6)] 7 :=
  combine (point 1) node2298
private theorem node2300 : Cert [(0,1), (0,1), (0,1), (0,1), (0,1), (0,3), (0,6)] 8 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,1), (0,3), (0,6)] 2 0 node2294 node2299
private theorem node2301 : Cert [(0,1), (0,1), (1,1), (1,1), (1,3), (1,6)] 7 :=
  combine node6 (move 1 node1398)
private theorem node2302 : Cert [(0,1), (2,3), (2,6)] 5 :=
  combine node4 (move 2 node574)
private theorem node2303 : Cert [(0,1), (0,3), (0,6)] 6 :=
  ask [(0,1), (0,3), (0,6)] 1 1 node2302 node666
private theorem node2304 : Cert [(0,0), (0,1), (0,3), (0,6)] 6 :=
  combine (point 1) node2303
private theorem node2305 : Cert [(0,0), (0,0), (0,1), (0,3), (0,6)] 6 :=
  combine (point 1) node2304
private theorem node2306 : Cert [(0,0), (0,0), (0,0), (0,1), (0,3), (0,6)] 6 :=
  combine (point 1) node2305
private theorem node2307 : Cert [(0,1), (0,1), (0,1), (0,1), (0,3), (0,6)] 8 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,3), (0,6)] 2 0 node2301 node2306
private theorem node2308 : Cert [(0,0), (1,2), (1,2), (1,2), (1,2), (1,4), (1,7)] 8 :=
  combine (point 1) (move 1 node2307)
private theorem node2309 : Cert [(0,2), (1,2), (1,2), (1,2), (1,2), (1,4), (1,7)] 9 :=
  ask [(0,2), (1,2), (1,2), (1,2), (1,2), (1,4), (1,7)] 0 0 (move 1 node2300) node2308
private theorem node2310 : Cert [(0,2), (1,2), (1,2), (1,2), (1,2), (1,4), (1,13)] 10 :=
  ask [(0,2), (1,2), (1,2), (1,2), (1,2), (1,4), (1,13)] 6 7 node2292 node2309
private theorem node2311 : Cert [(0,2), (6,11)] 5 :=
  combine node29 (move 6 node136)
private theorem node2312 : Cert [(0,2), (0,11)] 6 :=
  ask [(0,2), (0,11)] 1 5 node2311 node575
private theorem node2313 : Cert [(0,0), (0,2), (0,11)] 6 :=
  combine (point 1) node2312
private theorem node2314 : Cert [(0,2), (0,2), (2,2), (2,4), (2,13)] 9 :=
  combine node31 (move 2 node2313)
private theorem node2315 : Cert [(0,1), (0,1), (0,1), (0,4), (8,13)] 8 :=
  combine node844 (move 8 node136)
private theorem node2316 : Cert [(0,1), (0,1), (0,1), (0,4), (5,7)] 7 :=
  combine node844 (move 5 node29)
private theorem node2317 : Cert [(0,1), (0,1), (0,1), (2,4), (2,4)] 5 :=
  combine node11 (move 2 node31)
private theorem node2318 : Cert [(0,1), (0,1), (0,1), (0,4), (0,4)] 6 :=
  ask [(0,1), (0,1), (0,1), (0,4), (0,4)] 3 1 node2317 node2136
private theorem node2319 : Cert [(0,1), (0,1), (0,1), (0,4), (0,7)] 8 :=
  ask [(0,1), (0,1), (0,1), (0,4), (0,7)] 4 4 node2316 node2318
private theorem node2320 : Cert [(0,1), (0,1), (0,1), (0,4), (0,13)] 9 :=
  ask [(0,1), (0,1), (0,1), (0,4), (0,13)] 4 7 node2315 node2319
private theorem node2321 : Cert [(0,2), (0,2), (0,2), (0,4), (0,13)] 10 :=
  ask [(0,2), (0,2), (0,2), (0,4), (0,13)] 2 1 node2314 node2320
private theorem node2322 : Cert [(0,0), (0,2), (0,2), (0,2), (0,4), (0,13)] 10 :=
  combine (point 1) node2321
private theorem node2323 : Cert [(0,0), (0,0), (0,2), (0,2), (0,2), (0,4), (0,13)] 10 :=
  combine (point 1) node2322
private theorem node2324 : Cert [(0,2), (0,2), (0,2), (0,2), (0,2), (0,4), (0,13)] 11 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,2), (0,4), (0,13)] 1 0 node2310 node2323
private theorem node2325 : Cert [(0,3), (0,3), (0,3), (0,3), (0,3), (0,4), (0,13)] 12 :=
  ask [(0,3), (0,3), (0,3), (0,3), (0,3), (0,4), (0,13)] 4 2 node2291 node2324
private theorem node2326 : Cert [(0,3), (0,3), (0,3), (0,3), (0,3), (0,7), (0,13)] 13 :=
  ask [(0,3), (0,3), (0,3), (0,3), (0,3), (0,7), (0,13)] 5 4 node2286 node2325
private theorem node2327 : Cert [(0,3), (0,3), (0,3), (0,3), (0,7), (0,7), (0,13)] 14 :=
  ask [(0,3), (0,3), (0,3), (0,3), (0,7), (0,7), (0,13)] 4 3 node2285 node2326
private theorem node2328 : Cert [(0,3), (0,3), (0,3), (4,7), (4,7)] 9 :=
  combine node81 (move 4 node79)
private theorem node2329 : Cert [(0,3), (0,3), (0,3), (3,3), (3,7)] 8 :=
  combine node81 (move 3 node154)
private theorem node2330 : Cert [(0,2), (0,2), (0,2), (0,2), (5,7)] 7 :=
  combine node77 (move 5 node29)
private theorem node2331 : Cert [(0,2), (0,2), (0,2), (0,2), (0,7)] 8 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,7)] 4 4 node2330 node2191
private theorem node2332 : Cert [(0,3), (0,3), (0,3), (0,3), (0,7)] 9 :=
  ask [(0,3), (0,3), (0,3), (0,3), (0,7)] 3 2 node2329 node2331
private theorem node2333 : Cert [(0,3), (0,3), (0,3), (0,7), (0,7)] 10 :=
  ask [(0,3), (0,3), (0,3), (0,7), (0,7)] 3 3 node2328 node2332
private theorem node2334 : Cert [(0,3), (0,3), (0,3), (0,7), (0,7), (10,13)] 12 :=
  combine node2333 (move 10 node43)
private theorem node2335 : Cert [(0,2), (0,2), (0,2), (3,6), (3,6), (3,8)] 10 :=
  combine node33 (move 3 node427)
private theorem node2336 : Cert [(0,4), (0,6)] 5 :=
  ask [(0,4), (0,6)] 0 1 (move 2 node578) node261
private theorem node2337 : Cert [(0,0), (0,4), (0,6)] 5 :=
  combine (point 1) node2336
private theorem node2338 : Cert [(0,0), (0,0), (0,4), (0,6)] 5 :=
  combine (point 1) node2337
private theorem node2339 : Cert [(0,2), (1,2), (2,2), (2,2), (2,6), (2,8)] 8 :=
  combine node21 (move 2 node2338)
private theorem node2340 : Cert [(0,3), (4,5)] 3 :=
  combine node43 (move 4 node4)
private theorem node2341 : Cert [(0,3), (0,5)] 5 :=
  ask [(0,3), (0,5)] 1 3 node2340 node79
private theorem node2342 : Cert [(0,0), (0,7)] 3 :=
  combine (point 1) node1287
private theorem node2343 : Cert [(0,1), (0,7)] 4 :=
  ask [(0,1), (0,7)] 0 0 (move 1 node260) node2342
private theorem node2344 : Cert [(0,5), (0,7)] 6 :=
  ask [(0,5), (0,7)] 0 1 (move 2 node2341) node2343
private theorem node2345 : Cert [(0,0), (0,5), (0,7)] 6 :=
  combine (point 1) node2344
private theorem node2346 : Cert [(0,1), (0,5), (0,7)] 7 :=
  ask [(0,1), (0,5), (0,7)] 0 0 (move 1 node2337) node2345
private theorem node2347 : Cert [(0,0), (0,1), (0,5), (0,7)] 7 :=
  combine (point 1) node2346
private theorem node2348 : Cert [(0,0), (0,0), (0,1), (0,5), (0,7)] 7 :=
  combine (point 1) node2347
private theorem node2349 : Cert [(0,1), (1,1), (1,1), (1,2), (1,6), (1,8)] 8 :=
  combine node4 (move 1 node2348)
private theorem node2350 : Cert [(0,2), (1,2), (1,2), (1,2), (1,6), (1,8)] 9 :=
  ask [(0,2), (1,2), (1,2), (1,2), (1,6), (1,8)] 2 1 node2339 node2349
private theorem node2351 : Cert [(0,2), (3,6), (3,8)] 7 :=
  combine node29 (move 3 node2341)
private theorem node2352 : Cert [(0,2), (0,6), (0,8)] 8 :=
  ask [(0,2), (0,6), (0,8)] 1 2 node2351 node1225
private theorem node2353 : Cert [(0,0), (0,2), (0,6), (0,8)] 8 :=
  combine (point 1) node2352
private theorem node2354 : Cert [(0,2), (0,2), (0,6), (0,8)] 9 :=
  ask [(0,2), (0,2), (0,6), (0,8)] 0 0 (move 1 node1881) node2353
private theorem node2355 : Cert [(0,0), (0,2), (0,2), (0,6), (0,8)] 9 :=
  combine (point 1) node2354
private theorem node2356 : Cert [(0,0), (0,0), (0,2), (0,2), (0,6), (0,8)] 9 :=
  combine (point 1) node2355
private theorem node2357 : Cert [(0,2), (0,2), (0,2), (0,2), (0,6), (0,8)] 10 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,6), (0,8)] 1 0 node2350 node2356
private theorem node2358 : Cert [(0,2), (0,2), (0,2), (0,6), (0,6), (0,8)] 11 :=
  ask [(0,2), (0,2), (0,2), (0,6), (0,6), (0,8)] 3 2 node2335 node2357
private theorem node2359 : Cert [(0,2), (0,2), (3,6), (3,6), (3,8)] 9 :=
  combine node31 (move 3 node427)
private theorem node2360 : Cert [(0,2), (0,2), (2,2), (2,6), (2,8)] 8 :=
  combine node31 (move 2 node2337)
private theorem node2361 : Cert [(0,1), (0,1), (0,1), (3,6), (3,8)] 7 :=
  combine node11 (move 3 node2341)
private theorem node2362 : Cert [(0,1), (0,1), (0,1), (0,2), (5,8)] 6 :=
  combine node2200 (move 5 node43)
private theorem node2363 : Cert [(0,1), (0,1), (0,1), (0,2), (3,4)] 5 :=
  combine node2200 (move 3 node4)
private theorem node2364 : Cert [(0,1), (0,1), (0,1), (0,2), (0,4)] 6 :=
  ask [(0,1), (0,1), (0,1), (0,2), (0,4)] 4 2 node2363 node766
private theorem node2365 : Cert [(0,1), (0,1), (0,1), (0,2), (0,8)] 7 :=
  ask [(0,1), (0,1), (0,1), (0,2), (0,8)] 4 4 node2362 node2364
private theorem node2366 : Cert [(0,1), (0,1), (0,1), (0,6), (0,8)] 8 :=
  ask [(0,1), (0,1), (0,1), (0,6), (0,8)] 3 2 node2361 node2365
private theorem node2367 : Cert [(0,2), (0,2), (0,2), (0,6), (0,8)] 9 :=
  ask [(0,2), (0,2), (0,2), (0,6), (0,8)] 2 1 node2360 node2366
private theorem node2368 : Cert [(0,2), (0,2), (0,6), (0,6), (0,8)] 10 :=
  ask [(0,2), (0,2), (0,6), (0,6), (0,8)] 2 2 node2359 node2367
private theorem node2369 : Cert [(0,3), (4,7), (5,7)] 6 :=
  combine node43 (move 4 node125)
private theorem node2370 : Cert [(0,3), (0,7), (5,7)] 7 :=
  ask [(0,3), (0,7), (5,7)] 1 3 node2369 node933
private theorem node2371 : Cert [(0,3), (0,7), (5,7), (8,9)] 8 :=
  combine node2370 (move 8 node4)
private theorem node2372 : Cert [(0,3), (4,7), (5,7), (5,7)] 7 :=
  combine node43 (move 4 node330)
private theorem node2373 : Cert [(0,3), (0,3), (5,7), (5,7)] 7 :=
  combine node79 (move 5 node31)
private theorem node2374 : Cert [(0,3), (0,7), (5,7), (5,7)] 8 :=
  ask [(0,3), (0,7), (5,7), (5,7)] 1 3 node2372 node2373
private theorem node2375 : Cert [(0,3), (0,7), (5,7), (5,9)] 9 :=
  ask [(0,3), (0,7), (5,7), (5,9)] 3 7 node2371 node2374
private theorem node2376 : Cert [(0,1), (0,2), (2,2), (2,7)] 6 :=
  combine node66 (move 2 node258)
private theorem node2377 : Cert [(0,0), (0,0), (0,6)] 3 :=
  combine (point 1) node260
private theorem node2378 : Cert [(0,1), (1,1), (1,1), (1,7)] 4 :=
  combine node4 (move 1 node2377)
private theorem node2379 : Cert [(0,0), (0,1), (0,7)] 4 :=
  combine (point 1) node2343
private theorem node2380 : Cert [(0,0), (0,0), (0,1), (0,7)] 4 :=
  combine (point 1) node2379
private theorem node2381 : Cert [(0,1), (0,1), (0,1), (0,7)] 5 :=
  ask [(0,1), (0,1), (0,1), (0,7)] 1 0 node2378 node2380
private theorem node2382 : Cert [(0,1), (0,2), (0,2), (0,7)] 7 :=
  ask [(0,1), (0,2), (0,2), (0,7)] 2 1 node2376 node2381
private theorem node2383 : Cert [(0,0), (0,3), (0,3), (0,8)] 7 :=
  combine (point 1) node1677
private theorem node2384 : Cert [(0,2), (0,3), (0,3), (0,8)] 8 :=
  ask [(0,2), (0,3), (0,3), (0,8)] 0 0 (move 1 node2382) node2383
private theorem node2385 : Cert [(0,4), (4,4), (4,9)] 6 :=
  combine node105 (move 4 node258)
private theorem node2386 : Cert [(0,3), (3,3), (3,9)] 5 :=
  combine node43 (move 3 node260)
private theorem node2387 : Cert [(0,4), (3,4), (3,9)] 7 :=
  ask [(0,4), (3,4), (3,9)] 1 3 node2385 node2386
private theorem node2388 : Cert [(0,1), (0,1), (5,8)] 4 :=
  combine node6 (move 5 node43)
private theorem node2389 : Cert [(0,1), (0,1), (0,8)] 5 :=
  ask [(0,1), (0,1), (0,8)] 2 4 node2388 node493
private theorem node2390 : Cert [(0,2), (5,9)] 5 :=
  combine node29 (move 5 node105)
private theorem node2391 : Cert [(0,2), (0,9)] 6 :=
  ask [(0,2), (0,9)] 1 4 node2390 node578
private theorem node2392 : Cert [(0,0), (0,2), (0,9)] 6 :=
  combine (point 1) node2391
private theorem node2393 : Cert [(0,2), (0,2), (0,9)] 7 :=
  ask [(0,2), (0,2), (0,9)] 0 0 (move 1 node2389) node2392
private theorem node2394 : Cert [(0,4), (0,4), (0,9)] 8 :=
  ask [(0,4), (0,4), (0,9)] 1 2 node2387 node2393
private theorem node2395 : Cert [(0,0), (0,4), (0,4), (0,9)] 8 :=
  combine (point 1) node2394
private theorem node2396 : Cert [(0,3), (0,4), (0,4), (0,9)] 9 :=
  ask [(0,3), (0,4), (0,4), (0,9)] 0 0 (move 1 node2384) node2395
private theorem node2397 : Cert [(0,3), (0,7), (0,7), (0,9)] 10 :=
  ask [(0,3), (0,7), (0,7), (0,9)] 2 4 node2375 node2396
private theorem node2398 : Cert [(0,0), (0,3), (0,7), (0,7), (0,9)] 10 :=
  combine (point 1) node2397
private theorem node2399 : Cert [(0,3), (0,3), (0,7), (0,7), (0,9)] 11 :=
  ask [(0,3), (0,3), (0,7), (0,7), (0,9)] 0 0 (move 1 node2368) node2398
private theorem node2400 : Cert [(0,0), (0,3), (0,3), (0,7), (0,7), (0,9)] 11 :=
  combine (point 1) node2399
private theorem node2401 : Cert [(0,3), (0,3), (0,3), (0,7), (0,7), (0,9)] 12 :=
  ask [(0,3), (0,3), (0,3), (0,7), (0,7), (0,9)] 0 0 (move 1 node2358) node2400
private theorem node2402 : Cert [(0,3), (0,3), (0,3), (0,7), (0,7), (0,13)] 13 :=
  ask [(0,3), (0,3), (0,3), (0,7), (0,7), (0,13)] 5 9 node2334 node2401
private theorem node2403 : Cert [(0,4), (3,4), (6,8), (7,8)] 7 :=
  combine node107 (move 6 node21)
private theorem node2404 : Cert [(0,4), (4,4), (4,5)] 4 :=
  combine node106 (move 4 node4)
private theorem node2405 : Cert [(0,3), (3,3), (3,5)] 4 :=
  combine node43 (move 3 node30)
private theorem node2406 : Cert [(0,4), (3,4), (3,5)] 5 :=
  ask [(0,4), (3,4), (3,5)] 1 3 node2404 node2405
private theorem node2407 : Cert [(0,4), (3,4), (3,5), (7,8)] 6 :=
  combine node2406 (move 7 node4)
private theorem node2408 : Cert [(0,4), (3,4), (3,8), (7,8)] 8 :=
  ask [(0,4), (3,4), (3,8), (7,8)] 2 5 node2403 node2407
private theorem node2409 : Cert [(0,2), (0,2), (5,8), (7,8)] 6 :=
  combine node31 (move 5 node46)
private theorem node2410 : Cert [(0,2), (0,2), (0,4), (7,8)] 6 :=
  combine node643 (move 7 node4)
private theorem node2411 : Cert [(0,2), (0,2), (0,8), (7,8)] 7 :=
  ask [(0,2), (0,2), (0,8), (7,8)] 2 4 node2409 node2410
private theorem node2412 : Cert [(0,4), (0,4), (0,8), (7,8)] 9 :=
  ask [(0,4), (0,4), (0,8), (7,8)] 1 2 node2408 node2411
private theorem node2413 : Cert [(0,6), (0,6)] 6 :=
  ask [(0,6), (0,6)] 0 1 (move 2 node155) node261
private theorem node2414 : Cert [(0,0), (0,6), (0,6)] 6 :=
  combine (point 1) node2413
private theorem node2415 : Cert [(0,4), (0,6), (0,6)] 8 :=
  ask [(0,4), (0,6), (0,6)] 0 0 (move 1 node1205) node2414
private theorem node2416 : Cert [(0,0), (0,4), (0,6), (0,6)] 8 :=
  combine (point 1) node2415
private theorem node2417 : Cert [(0,4), (0,4), (0,6), (0,6)] 9 :=
  ask [(0,4), (0,4), (0,6), (0,6)] 0 0 (move 1 node1207) node2416
private theorem node2418 : Cert [(0,4), (0,4), (0,8), (0,8)] 10 :=
  ask [(0,4), (0,4), (0,8), (0,8)] 3 6 node2412 node2417
private theorem node2419 : Cert [(0,4), (0,4), (0,8), (0,8), (11,14)] 12 :=
  combine node2418 (move 11 node43)
private theorem node2420 : Cert [(0,4), (4,4), (4,8), (6,8), (6,10)] 9 :=
  combine node106 (move 4 node1534)
private theorem node2421 : Cert [(0,5), (3,5), (6,7)] 6 :=
  combine node589 (move 6 node4)
private theorem node2422 : Cert [(0,5), (3,5), (3,7)] 7 :=
  ask [(0,5), (3,5), (3,7)] 2 5 node2421 node591
private theorem node2423 : Cert [(0,3), (3,3), (3,8), (6,8), (6,10)] 9 :=
  combine node44 (move 3 node2422)
private theorem node2424 : Cert [(0,4), (3,4), (3,8), (6,8), (6,10)] 10 :=
  ask [(0,4), (3,4), (3,8), (6,8), (6,10)] 1 3 node2420 node2423
private theorem node2425 : Cert [(0,0), (0,2), (0,8), (6,8)] 7 :=
  combine (point 1) node1520
private theorem node2426 : Cert [(0,2), (0,2), (0,8), (6,8)] 8 :=
  ask [(0,2), (0,2), (0,8), (6,8)] 0 0 (move 1 node1512) node2425
private theorem node2427 : Cert [(0,2), (0,2), (0,8), (6,8), (9,10)] 9 :=
  combine node2426 (move 9 node4)
private theorem node2428 : Cert [(0,2), (0,2), (0,8), (6,8), (6,10)] 10 :=
  ask [(0,2), (0,2), (0,8), (6,8), (6,10)] 4 8 node2427 node1527
private theorem node2429 : Cert [(0,4), (0,4), (0,8), (6,8), (6,10)] 11 :=
  ask [(0,4), (0,4), (0,8), (6,8), (6,10)] 1 2 node2424 node2428
private theorem node2430 : Cert [(0,2), (0,2), (0,3), (3,3), (3,8)] 8 :=
  combine node210 (move 3 node258)
private theorem node2431 : Cert [(0,2), (0,2), (0,2), (0,2), (5,8)] 7 :=
  combine node77 (move 5 node43)
private theorem node2432 : Cert [(0,2), (0,2), (0,2), (0,2), (0,8)] 8 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,8)] 4 4 node2431 node2191
private theorem node2433 : Cert [(0,2), (0,2), (0,3), (0,3), (0,8)] 9 :=
  ask [(0,2), (0,2), (0,3), (0,3), (0,8)] 3 2 node2430 node2432
private theorem node2434 : Cert [(0,0), (0,3), (0,4), (0,4), (0,9)] 9 :=
  combine (point 1) node2396
private theorem node2435 : Cert [(0,3), (0,3), (0,4), (0,4), (0,9)] 10 :=
  ask [(0,3), (0,3), (0,4), (0,4), (0,9)] 0 0 (move 1 node2433) node2434
private theorem node2436 : Cert [(0,2), (0,3), (0,3)] 5 :=
  ask [(0,2), (0,3), (0,3)] 0 0 (move 1 node270) node80
private theorem node2437 : Cert [(0,3), (0,4), (0,4)] 6 :=
  ask [(0,3), (0,4), (0,4)] 0 0 (move 1 node2436) node232
private theorem node2438 : Cert [(0,4), (0,5), (0,5)] 7 :=
  ask [(0,4), (0,5), (0,5)] 0 0 (move 1 node2437) node484
private theorem node2439 : Cert [(0,4), (0,5), (0,5), (7,10)] 9 :=
  combine node2438 (move 7 node43)
private theorem node2440 : Cert [(0,1), (0,2), (2,2), (2,3)] 4 :=
  combine node66 (move 2 node5)
private theorem node2441 : Cert [(0,1), (0,2), (0,2), (0,3)] 5 :=
  ask [(0,1), (0,2), (0,2), (0,3)] 2 1 node2440 node560
private theorem node2442 : Cert [(0,2), (0,3), (0,3), (0,4)] 7 :=
  ask [(0,2), (0,3), (0,3), (0,4)] 0 0 (move 1 node2441) node892
private theorem node2443 : Cert [(0,0), (0,4), (0,5)] 5 :=
  combine (point 1) node2152
private theorem node2444 : Cert [(0,4), (0,4), (0,5)] 7 :=
  ask [(0,4), (0,4), (0,5)] 0 0 (move 1 node891) node2443
private theorem node2445 : Cert [(0,0), (0,4), (0,4), (0,5)] 7 :=
  combine (point 1) node2444
private theorem node2446 : Cert [(0,3), (0,4), (0,4), (0,5)] 8 :=
  ask [(0,3), (0,4), (0,4), (0,5)] 0 0 (move 1 node2442) node2445
private theorem node2447 : Cert [(0,5), (0,5), (5,6)] 6 :=
  combine node468 (move 5 node4)
private theorem node2448 : Cert [(0,5), (0,5), (0,6)] 7 :=
  ask [(0,5), (0,5), (0,6)] 2 4 node2447 node233
private theorem node2449 : Cert [(0,0), (0,5), (0,5), (0,6)] 7 :=
  combine (point 1) node2448
private theorem node2450 : Cert [(0,4), (0,5), (0,5), (0,6)] 9 :=
  ask [(0,4), (0,5), (0,5), (0,6)] 0 0 (move 1 node2446) node2449
private theorem node2451 : Cert [(0,4), (0,5), (0,5), (0,10)] 10 :=
  ask [(0,4), (0,5), (0,5), (0,10)] 3 6 node2439 node2450
private theorem node2452 : Cert [(0,0), (0,4), (0,5), (0,5), (0,10)] 10 :=
  combine (point 1) node2451
private theorem node2453 : Cert [(0,4), (0,4), (0,5), (0,5), (0,10)] 11 :=
  ask [(0,4), (0,4), (0,5), (0,5), (0,10)] 0 0 (move 1 node2435) node2452
private theorem node2454 : Cert [(0,4), (0,4), (0,8), (0,8), (0,10)] 12 :=
  ask [(0,4), (0,4), (0,8), (0,8), (0,10)] 3 5 node2429 node2453
private theorem node2455 : Cert [(0,4), (0,4), (0,8), (0,8), (0,14)] 13 :=
  ask [(0,4), (0,4), (0,8), (0,8), (0,14)] 4 10 node2419 node2454
private theorem node2456 : Cert [(0,0), (0,4), (0,4), (0,8), (0,8), (0,14)] 13 :=
  combine (point 1) node2455
private theorem node2457 : Cert [(0,4), (0,4), (0,4), (0,8), (0,8), (0,14)] 14 :=
  ask [(0,4), (0,4), (0,4), (0,8), (0,8), (0,14)] 0 0 (move 1 node2402) node2456
private theorem node2458 : Cert [(0,0), (0,4), (0,4), (0,4), (0,8), (0,8), (0,14)] 14 :=
  combine (point 1) node2457
private theorem node2459 : Cert [(0,4), (0,4), (0,4), (0,4), (0,8), (0,8), (0,14)] 15 :=
  ask [(0,4), (0,4), (0,4), (0,4), (0,8), (0,8), (0,14)] 0 0 (move 1 node2327) node2458
private theorem node2460 : Cert [(0,4), (0,4), (0,4), (0,4), (0,8), (0,8), (0,14), (14,14)] 15 :=
  combine node2459 (move 14 (point 1))
private theorem node2461 : Cert [(0,4), (0,4), (0,4), (0,4), (5,8), (5,8)] 11 :=
  combine node483 (move 5 node79)
private theorem node2462 : Cert [(0,4), (0,4), (0,4), (0,4), (4,4), (4,8)] 10 :=
  combine node483 (move 4 node154)
private theorem node2463 : Cert [(0,3), (0,3), (2,3), (2,3), (2,3), (6,8)] 8 :=
  combine node735 (move 6 node29)
private theorem node2464 : Cert [(0,2), (0,2), (1,2), (2,2), (2,2), (2,4)] 6 :=
  combine node458 (move 2 node59)
private theorem node2465 : Cert [(0,1), (0,1), (1,1), (1,1), (1,2), (1,4)] 5 :=
  combine node6 (move 1 node559)
private theorem node2466 : Cert [(0,2), (0,2), (1,2), (1,2), (1,2), (1,4)] 7 :=
  ask [(0,2), (0,2), (1,2), (1,2), (1,2), (1,4)] 3 1 node2464 node2465
private theorem node2467 : Cert [(0,0), (0,3), (2,3), (2,3), (2,3), (2,5)] 6 :=
  combine (point 1) node1467
private theorem node2468 : Cert [(0,3), (0,3), (2,3), (2,3), (2,3), (2,5)] 8 :=
  ask [(0,3), (0,3), (2,3), (2,3), (2,3), (2,5)] 0 0 (move 1 node2466) node2467
private theorem node2469 : Cert [(0,3), (0,3), (2,3), (2,3), (2,3), (2,8)] 9 :=
  ask [(0,3), (0,3), (2,3), (2,3), (2,3), (2,8)] 5 5 node2463 node2468
private theorem node2470 : Cert [(0,1), (0,1), (0,1), (0,3), (0,3), (6,8)] 8 :=
  combine node1456 (move 6 node29)
private theorem node2471 : Cert [(0,1), (0,1), (0,1), (0,3), (0,3), (4,5)] 7 :=
  combine node1456 (move 4 node4)
private theorem node2472 : Cert [(0,1), (0,1), (0,1), (0,3), (0,3), (0,5)] 8 :=
  ask [(0,1), (0,1), (0,1), (0,3), (0,3), (0,5)] 5 3 node2471 node1865
private theorem node2473 : Cert [(0,1), (0,1), (0,1), (0,3), (0,3), (0,8)] 9 :=
  ask [(0,1), (0,1), (0,1), (0,3), (0,3), (0,8)] 5 5 node2470 node2472
private theorem node2474 : Cert [(0,3), (0,3), (0,3), (0,3), (0,3), (0,8)] 10 :=
  ask [(0,3), (0,3), (0,3), (0,3), (0,3), (0,8)] 2 1 node2469 node2473
private theorem node2475 : Cert [(0,4), (0,4), (0,4), (0,4), (0,4), (0,8)] 11 :=
  ask [(0,4), (0,4), (0,4), (0,4), (0,4), (0,8)] 4 3 node2462 node2474
private theorem node2476 : Cert [(0,4), (0,4), (0,4), (0,4), (0,8), (0,8)] 12 :=
  ask [(0,4), (0,4), (0,4), (0,4), (0,8), (0,8)] 4 4 node2461 node2475
private theorem node2477 : Cert [(0,4), (0,4), (0,4), (0,4), (0,8), (0,8), (10,13)] 14 :=
  combine node2476 (move 10 node43)
private theorem node2478 : Cert [(0,4), (0,4), (0,4), (0,4), (0,8), (0,8), (8,9)] 13 :=
  combine node2476 (move 8 node4)
private theorem node2479 : Cert [(0,2), (0,2), (0,2), (2,2), (2,5), (2,5), (2,5)] 9 :=
  combine node33 (move 2 node82)
private theorem node2480 : Cert [(0,1), (0,1), (0,1), (0,1), (2,5), (2,5), (2,5)] 8 :=
  combine node76 (move 2 node81)
private theorem node2481 : Cert [(0,0), (0,0), (0,0), (0,4), (0,4)] 5 :=
  combine (point 1) node1352
private theorem node2482 : Cert [(0,1), (0,1), (1,1), (1,1), (1,1), (1,5), (1,5)] 7 :=
  combine node6 (move 1 node2481)
private theorem node2483 : Cert [(0,0), (0,1), (0,1), (0,5), (0,5)] 7 :=
  combine (point 1) node1364
private theorem node2484 : Cert [(0,0), (0,0), (0,1), (0,1), (0,5), (0,5)] 7 :=
  combine (point 1) node2483
private theorem node2485 : Cert [(0,0), (0,0), (0,0), (0,1), (0,1), (0,5), (0,5)] 7 :=
  combine (point 1) node2484
private theorem node2486 : Cert [(0,1), (0,1), (0,1), (0,1), (0,1), (0,5), (0,5)] 8 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,1), (0,5), (0,5)] 2 0 node2482 node2485
private theorem node2487 : Cert [(0,1), (0,1), (0,1), (0,1), (0,5), (0,5), (0,5)] 9 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,5), (0,5), (0,5)] 4 1 node2480 node2486
private theorem node2488 : Cert [(0,2), (0,2), (0,2), (0,2), (0,5), (0,5), (0,5)] 10 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,5), (0,5), (0,5)] 3 1 node2479 node2487
private theorem node2489 : Cert [(0,2), (0,2), (2,2), (2,5), (2,5)] 7 :=
  combine node31 (move 2 node80)
private theorem node2490 : Cert [(0,2), (0,2), (0,2), (0,5), (0,5)] 8 :=
  ask [(0,2), (0,2), (0,2), (0,5), (0,5)] 2 1 node2489 node1360
private theorem node2491 : Cert [(0,2), (0,2), (0,2), (0,5), (0,5), (5,5)] 8 :=
  combine node2490 (move 5 (point 1))
private theorem node2492 : Cert [(0,2), (0,2), (2,2), (2,4), (2,4)] 6 :=
  combine node31 (move 2 node32)
private theorem node2493 : Cert [(0,2), (0,2), (0,2), (0,4), (0,4)] 7 :=
  ask [(0,2), (0,2), (0,2), (0,4), (0,4)] 2 1 node2492 node2318
private theorem node2494 : Cert [(0,2), (0,2), (0,2), (0,4), (0,4), (4,4)] 7 :=
  combine node2493 (move 4 (point 1))
private theorem node2495 : Cert [(0,2), (1,2), (2,2), (2,3), (2,3), (2,3)] 5 :=
  combine node22 (move 2 node11)
private theorem node2496 : Cert [(0,1), (1,1), (1,1), (1,3), (1,3), (1,3)] 5 :=
  combine node4 (move 1 node35)
private theorem node2497 : Cert [(0,2), (1,2), (1,2), (1,3), (1,3), (1,3)] 6 :=
  ask [(0,2), (1,2), (1,2), (1,3), (1,3), (1,3)] 2 1 node2495 node2496
private theorem node2498 : Cert [(0,1), (1,2), (1,2), (1,2)] 3 :=
  combine node4 (move 1 node11)
private theorem node2499 : Cert [(0,1), (0,2), (0,2), (0,2)] 4 :=
  ask [(0,1), (0,2), (0,2), (0,2)] 1 0 node2498 node1449
private theorem node2500 : Cert [(0,2), (0,3), (0,3), (0,3)] 6 :=
  ask [(0,2), (0,3), (0,3), (0,3)] 0 0 (move 1 node2499) node82
private theorem node2501 : Cert [(0,0), (0,2), (0,3), (0,3), (0,3)] 6 :=
  combine (point 1) node2500
private theorem node2502 : Cert [(0,0), (0,0), (0,2), (0,3), (0,3), (0,3)] 6 :=
  combine (point 1) node2501
private theorem node2503 : Cert [(0,2), (0,2), (0,2), (0,3), (0,3), (0,3)] 7 :=
  ask [(0,2), (0,2), (0,2), (0,3), (0,3), (0,3)] 1 0 node2497 node2502
private theorem node2504 : Cert [(0,2), (0,2), (0,2), (0,4), (0,4), (0,4)] 8 :=
  ask [(0,2), (0,2), (0,2), (0,4), (0,4), (0,4)] 5 3 node2494 node2503
private theorem node2505 : Cert [(0,2), (0,2), (0,2), (0,5), (0,5), (0,5)] 9 :=
  ask [(0,2), (0,2), (0,2), (0,5), (0,5), (0,5)] 5 4 node2491 node2504
private theorem node2506 : Cert [(0,2), (0,2), (0,5), (0,5), (0,5)] 9 :=
  ask [(0,2), (0,2), (0,5), (0,5), (0,5)] 0 0 (move 1 node1256) node2220
private theorem node2507 : Cert [(0,3), (0,6), (0,6), (0,6)] 9 :=
  ask [(0,3), (0,6), (0,6), (0,6)] 0 0 (move 1 node2219) node497
private theorem node2508 : Cert [(0,0), (0,3), (0,6), (0,6), (0,6)] 9 :=
  combine (point 1) node2507
private theorem node2509 : Cert [(0,3), (0,3), (0,6), (0,6), (0,6)] 10 :=
  ask [(0,3), (0,3), (0,6), (0,6), (0,6)] 0 0 (move 1 node2506) node2508
private theorem node2510 : Cert [(0,0), (0,3), (0,3), (0,6), (0,6), (0,6)] 10 :=
  combine (point 1) node2509
private theorem node2511 : Cert [(0,3), (0,3), (0,3), (0,6), (0,6), (0,6)] 11 :=
  ask [(0,3), (0,3), (0,3), (0,6), (0,6), (0,6)] 0 0 (move 1 node2505) node2510
private theorem node2512 : Cert [(0,0), (0,3), (0,3), (0,3), (0,6), (0,6), (0,6)] 11 :=
  combine (point 1) node2511
private theorem node2513 : Cert [(0,3), (0,3), (0,3), (0,3), (0,6), (0,6), (0,6)] 12 :=
  ask [(0,3), (0,3), (0,3), (0,3), (0,6), (0,6), (0,6)] 0 0 (move 1 node2488) node2512
private theorem node2514 : Cert [(0,7), (0,7), (0,7)] 8 :=
  ask [(0,7), (0,7), (0,7)] 1 3 node451 node934
private theorem node2515 : Cert [(0,0), (0,7), (0,7), (0,7)] 8 :=
  combine (point 1) node2514
private theorem node2516 : Cert [(0,4), (0,7), (0,7), (0,7)] 10 :=
  ask [(0,4), (0,7), (0,7), (0,7)] 0 0 (move 1 node2507) node2515
private theorem node2517 : Cert [(0,0), (0,4), (0,7), (0,7), (0,7)] 10 :=
  combine (point 1) node2516
private theorem node2518 : Cert [(0,4), (0,4), (0,7), (0,7), (0,7)] 11 :=
  ask [(0,4), (0,4), (0,7), (0,7), (0,7)] 0 0 (move 1 node2509) node2517
private theorem node2519 : Cert [(0,0), (0,4), (0,4), (0,7), (0,7), (0,7)] 11 :=
  combine (point 1) node2518
private theorem node2520 : Cert [(0,4), (0,4), (0,4), (0,7), (0,7), (0,7)] 12 :=
  ask [(0,4), (0,4), (0,4), (0,7), (0,7), (0,7)] 0 0 (move 1 node2511) node2519
private theorem node2521 : Cert [(0,0), (0,4), (0,4), (0,4), (0,7), (0,7), (0,7)] 12 :=
  combine (point 1) node2520
private theorem node2522 : Cert [(0,4), (0,4), (0,4), (0,4), (0,7), (0,7), (0,7)] 13 :=
  ask [(0,4), (0,4), (0,4), (0,4), (0,7), (0,7), (0,7)] 0 0 (move 1 node2513) node2521
private theorem node2523 : Cert [(0,4), (0,4), (0,4), (0,4), (0,8), (0,8), (0,9)] 14 :=
  ask [(0,4), (0,4), (0,4), (0,4), (0,8), (0,8), (0,9)] 6 7 node2478 node2522
private theorem node2524 : Cert [(0,4), (0,4), (0,4), (0,4), (0,8), (0,8), (0,13)] 15 :=
  ask [(0,4), (0,4), (0,4), (0,4), (0,8), (0,8), (0,13)] 6 9 node2477 node2523
private theorem node2525 : Cert [(0,4), (0,4), (0,4), (0,4), (0,8), (0,8), (0,13), (13,13)] 15 :=
  combine node2524 (move 13 (point 1))
private theorem node2526 : Cert [(0,4), (0,4), (0,4), (0,4), (0,8), (0,8), (0,14), (13,14)] 16 :=
  ask [(0,4), (0,4), (0,4), (0,4), (0,8), (0,8), (0,14), (13,14)] 7 13 node2460 node2525
private theorem node2527 : Cert [(0,4), (0,4), (0,4), (0,4), (0,14), (0,14), (0,14), (13,14)] 17 :=
  ask [(0,4), (0,4), (0,4), (0,4), (0,14), (0,14), (0,14), (13,14)] 5 8 node2284 node2526
private theorem node2528 : Cert [(0,5), (0,5), (4,5), (10,15), (13,15), (14,15), (14,15)] 12 :=
  combine node151 (move 10 node2238)
private theorem node2529 : Cert [(0,5), (0,5), (5,5), (5,9)] 8 :=
  combine node468 (move 5 node154)
private theorem node2530 : Cert [(0,4), (0,4), (4,4), (4,9)] 8 :=
  combine node155 (move 4 node258)
private theorem node2531 : Cert [(0,5), (0,5), (4,5), (4,9)] 9 :=
  ask [(0,5), (0,5), (4,5), (4,9)] 2 4 node2529 node2530
private theorem node2532 : Cert [(0,5), (0,5), (4,5), (4,9), (13,15), (14,15), (14,15)] 12 :=
  combine node2531 (move 13 node129)
private theorem node2533 : Cert [(0,5), (0,5), (4,5), (4,15), (13,15), (14,15), (14,15)] 13 :=
  ask [(0,5), (0,5), (4,5), (4,15), (13,15), (14,15), (14,15)] 3 9 node2528 node2532
private theorem node2534 : Cert [(0,5), (0,5), (4,5), (8,12), (10,12)] 10 :=
  combine node151 (move 8 node170)
private theorem node2535 : Cert [(0,5), (0,5), (5,5), (5,7)] 7 :=
  combine node469 (move 5 node29)
private theorem node2536 : Cert [(0,4), (0,4), (4,4), (4,7)] 7 :=
  combine node156 (move 4 node43)
private theorem node2537 : Cert [(0,5), (0,5), (4,5), (4,7)] 8 :=
  ask [(0,5), (0,5), (4,5), (4,7)] 2 4 node2535 node2536
private theorem node2538 : Cert [(0,5), (0,5), (4,5), (4,7), (10,12)] 10 :=
  combine node2537 (move 10 node29)
private theorem node2539 : Cert [(0,5), (0,5), (4,5), (4,12), (10,12)] 11 :=
  ask [(0,5), (0,5), (4,5), (4,12), (10,12)] 3 7 node2534 node2538
private theorem node2540 : Cert [(0,5), (0,5), (4,5), (4,12), (10,12), (14,15), (14,15)] 13 :=
  combine node2539 (move 14 node6)
private theorem node2541 : Cert [(0,5), (0,5), (4,5), (4,15), (10,15), (14,15), (14,15)] 14 :=
  ask [(0,5), (0,5), (4,5), (4,15), (10,15), (14,15), (14,15)] 4 12 node2533 node2540
private theorem node2542 : Cert [(0,5), (0,5), (4,5), (8,13), (10,13), (10,13)] 12 :=
  combine node151 (move 8 node103)
private theorem node2543 : Cert [(0,5), (0,5), (4,5), (4,7), (10,13), (10,13)] 12 :=
  combine node2537 (move 10 node79)
private theorem node2544 : Cert [(0,5), (0,5), (4,5), (4,13), (10,13), (10,13)] 13 :=
  ask [(0,5), (0,5), (4,5), (4,13), (10,13), (10,13)] 3 7 node2542 node2543
private theorem node2545 : Cert [(0,5), (0,5), (4,5), (4,13), (10,13), (10,13), (14,15)] 14 :=
  combine node2544 (move 14 node4)
private theorem node2546 : Cert [(0,5), (0,5), (4,5), (4,15), (10,15), (10,15), (14,15)] 15 :=
  ask [(0,5), (0,5), (4,5), (4,15), (10,15), (10,15), (14,15)] 5 13 node2541 node2545
private theorem node2547 : Cert [(0,5), (0,5), (4,5), (4,9), (4,9), (12,15)] 13 :=
  combine node1377 (move 12 node43)
private theorem node2548 : Cert [(0,5), (0,5), (4,5), (6,9), (6,9), (6,11)] 12 :=
  combine node151 (move 6 node427)
private theorem node2549 : Cert [(0,5), (0,5), (4,5), (4,5), (7,9), (7,11)] 11 :=
  combine node541 (move 7 node578)
private theorem node2550 : Cert [(0,5), (0,5), (4,5), (4,5), (6,6)] 7 :=
  combine node541 (move 6 (point 1))
private theorem node2551 : Cert [(0,5), (0,5), (4,5), (4,5), (4,6)] 8 :=
  ask [(0,5), (0,5), (4,5), (4,5), (4,6)] 4 5 node2550 node159
private theorem node2552 : Cert [(0,5), (0,5), (4,5), (4,5), (4,6), (9,11)] 10 :=
  combine node2551 (move 9 node29)
private theorem node2553 : Cert [(0,5), (0,5), (4,5), (4,5), (4,6), (7,8)] 9 :=
  combine node2551 (move 7 node4)
private theorem node2554 : Cert [(0,5), (0,5), (4,5), (5,5), (5,6), (5,6)] 8 :=
  combine node152 (move 5 node6)
private theorem node2555 : Cert [(0,4), (0,4), (4,4), (4,4), (4,6), (4,6)] 8 :=
  combine node157 (move 4 node31)
private theorem node2556 : Cert [(0,5), (0,5), (4,5), (4,5), (4,6), (4,6)] 9 :=
  ask [(0,5), (0,5), (4,5), (4,5), (4,6), (4,6)] 3 4 node2554 node2555
private theorem node2557 : Cert [(0,5), (0,5), (4,5), (4,5), (4,6), (4,8)] 10 :=
  ask [(0,5), (0,5), (4,5), (4,5), (4,6), (4,8)] 5 6 node2553 node2556
private theorem node2558 : Cert [(0,5), (0,5), (4,5), (4,5), (4,6), (4,11)] 11 :=
  ask [(0,5), (0,5), (4,5), (4,5), (4,6), (4,11)] 5 8 node2552 node2557
private theorem node2559 : Cert [(0,5), (0,5), (4,5), (4,5), (4,9), (4,11)] 12 :=
  ask [(0,5), (0,5), (4,5), (4,5), (4,9), (4,11)] 4 6 node2549 node2558
private theorem node2560 : Cert [(0,5), (0,5), (4,5), (4,9), (4,9), (4,11)] 13 :=
  ask [(0,5), (0,5), (4,5), (4,9), (4,9), (4,11)] 3 5 node2548 node2559
private theorem node2561 : Cert [(0,5), (0,5), (4,5), (4,9), (4,9), (4,15)] 14 :=
  ask [(0,5), (0,5), (4,5), (4,9), (4,9), (4,15)] 5 11 node2547 node2560
private theorem node2562 : Cert [(0,5), (0,5), (4,5), (4,9), (4,9), (4,15), (15,15)] 14 :=
  combine node2561 (move 15 (point 1))
private theorem node2563 : Cert [(0,5), (0,5), (5,5), (5,9), (5,9), (5,14)] 13 :=
  combine node468 (move 5 node2395)
private theorem node2564 : Cert [(0,5), (0,5), (7,10)] 7 :=
  combine node468 (move 7 node43)
private theorem node2565 : Cert [(0,5), (0,5), (0,10)] 8 :=
  ask [(0,5), (0,5), (0,10)] 2 6 node2564 node2448
private theorem node2566 : Cert [(0,0), (0,5), (0,5), (0,10)] 8 :=
  combine (point 1) node2565
private theorem node2567 : Cert [(0,4), (0,4), (4,4), (4,9), (4,9), (4,14)] 13 :=
  combine node155 (move 4 node2566)
private theorem node2568 : Cert [(0,5), (0,5), (4,5), (4,9), (4,9), (4,14)] 14 :=
  ask [(0,5), (0,5), (4,5), (4,9), (4,9), (4,14)] 2 4 node2563 node2567
private theorem node2569 : Cert [(0,5), (0,5), (4,5), (4,9), (4,9), (4,14), (14,14)] 14 :=
  combine node2568 (move 14 (point 1))
private theorem node2570 : Cert [(0,5), (0,5), (4,5), (4,9), (4,9), (4,15), (14,15)] 15 :=
  ask [(0,5), (0,5), (4,5), (4,9), (4,9), (4,15), (14,15)] 6 14 node2562 node2569
private theorem node2571 : Cert [(0,5), (0,5), (4,5), (4,15), (4,15), (4,15), (14,15)] 16 :=
  ask [(0,5), (0,5), (4,5), (4,15), (4,15), (4,15), (14,15)] 4 9 node2546 node2570
private theorem node2572 : Cert [(0,2), (0,2), (4,6), (5,6)] 6 :=
  combine node31 (move 4 node21)
private theorem node2573 : Cert [(0,2), (0,2), (0,3), (5,6)] 6 :=
  combine node210 (move 5 node4)
private theorem node2574 : Cert [(0,2), (0,2), (0,6), (5,6)] 7 :=
  ask [(0,2), (0,2), (0,6), (5,6)] 2 3 node2572 node2573
private theorem node2575 : Cert [(0,1), (2,4), (2,8), (7,8)] 7 :=
  combine node4 (move 2 node1058)
private theorem node2576 : Cert [(0,4), (2,4), (2,8), (7,8)] 8 :=
  ask [(0,4), (2,4), (2,8), (7,8)] 0 1 (move 2 node2574) node2575
private theorem node2577 : Cert [(0,8), (2,8), (2,8), (7,8)] 9 :=
  ask [(0,8), (2,8), (2,8), (7,8)] 1 4 node610 node2576
private theorem node2578 : Cert [(0,3), (0,3), (0,3), (7,15), (9,15), (9,15), (14,15)] 14 :=
  combine node81 (move 7 node2577)
private theorem node2579 : Cert [(0,3), (0,3), (0,3), (0,6), (9,15), (9,15), (14,15)] 14 :=
  combine node2266 (move 9 node875)
private theorem node2580 : Cert [(0,3), (0,3), (0,3), (0,15), (9,15), (9,15), (14,15)] 15 :=
  ask [(0,3), (0,3), (0,3), (0,15), (9,15), (9,15), (14,15)] 3 6 node2578 node2579
private theorem node2581 : Cert [(0,4), (4,4), (4,11)] 6 :=
  combine node105 (move 4 node2342)
private theorem node2582 : Cert [(0,0), (0,8)] 4 :=
  combine (point 1) node1310
private theorem node2583 : Cert [(0,3), (3,3), (3,11)] 6 :=
  combine node43 (move 3 node2582)
private theorem node2584 : Cert [(0,4), (3,4), (3,11)] 7 :=
  ask [(0,4), (3,4), (3,11)] 1 3 node2581 node2583
private theorem node2585 : Cert [(0,1), (0,1), (6,10)] 5 :=
  combine node6 (move 6 node105)
private theorem node2586 : Cert [(0,1), (0,1), (0,10)] 6 :=
  ask [(0,1), (0,1), (0,10)] 2 5 node2585 node441
private theorem node2587 : Cert [(0,2), (0,2), (0,11)] 7 :=
  ask [(0,2), (0,2), (0,11)] 0 0 (move 1 node2586) node2313
private theorem node2588 : Cert [(0,4), (0,4), (0,11)] 8 :=
  ask [(0,4), (0,4), (0,11)] 1 2 node2584 node2587
private theorem node2589 : Cert [(0,4), (0,4), (0,11), (11,11)] 8 :=
  combine node2588 (move 11 (point 1))
private theorem node2590 : Cert [(0,4), (0,4), (0,10), (10,10)] 8 :=
  combine node2140 (move 10 (point 1))
private theorem node2591 : Cert [(0,4), (0,4), (0,11), (10,11)] 9 :=
  ask [(0,4), (0,4), (0,11), (10,11)] 3 10 node2589 node2590
private theorem node2592 : Cert [(0,3), (0,3), (0,3), (4,8), (4,8), (4,15), (14,15)] 14 :=
  combine node81 (move 4 node2591)
private theorem node2593 : Cert [(0,5), (8,12)] 6 :=
  combine node136 (move 8 node105)
private theorem node2594 : Cert [(0,5), (0,12)] 7 :=
  ask [(0,5), (0,12)] 1 7 node2593 node2344
private theorem node2595 : Cert [(0,5), (0,12), (12,12)] 7 :=
  combine node2594 (move 12 (point 1))
private theorem node2596 : Cert [(0,5), (7,11)] 6 :=
  combine node136 (move 7 node105)
private theorem node2597 : Cert [(0,5), (0,6)] 5 :=
  ask [(0,5), (0,6)] 0 1 (move 2 node832) node261
private theorem node2598 : Cert [(0,5), (0,11)] 7 :=
  ask [(0,5), (0,11)] 1 6 node2596 node2597
private theorem node2599 : Cert [(0,5), (0,11), (11,11)] 7 :=
  combine node2598 (move 11 (point 1))
private theorem node2600 : Cert [(0,5), (0,12), (11,12)] 8 :=
  ask [(0,5), (0,12), (11,12)] 2 11 node2595 node2599
private theorem node2601 : Cert [(0,3), (0,3), (0,3), (3,3), (3,8), (3,15), (14,15)] 13 :=
  combine node2043 (move 3 node2600)
private theorem node2602 : Cert [(0,2), (0,2), (0,2), (0,2), (0,8), (10,15), (14,15)] 12 :=
  combine node2432 (move 10 node138)
private theorem node2603 : Cert [(0,2), (0,2), (0,2), (0,2), (4,8), (4,9)] 10 :=
  combine node77 (move 4 node2152)
private theorem node2604 : Cert [(0,2), (0,2), (0,2), (0,2), (0,3), (6,9)] 8 :=
  combine node1094 (move 6 node43)
private theorem node2605 : Cert [(0,2), (0,2), (0,2), (2,2), (2,3), (2,5)] 7 :=
  combine node33 (move 2 node558)
private theorem node2606 : Cert [(0,1), (0,1), (0,1), (0,1), (0,3), (4,5)] 6 :=
  combine node628 (move 4 node4)
private theorem node2607 : Cert [(0,1), (0,1), (1,1), (1,1), (1,3), (1,3)] 5 :=
  combine node6 (move 1 node1449)
private theorem node2608 : Cert [(0,0), (0,0), (0,0), (0,1), (0,3), (0,3)] 5 :=
  combine (point 1) node1452
private theorem node2609 : Cert [(0,1), (0,1), (0,1), (0,1), (0,3), (0,3)] 6 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,3), (0,3)] 2 0 node2607 node2608
private theorem node2610 : Cert [(0,1), (0,1), (0,1), (0,1), (0,3), (0,5)] 7 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,3), (0,5)] 5 3 node2606 node2609
private theorem node2611 : Cert [(0,2), (0,2), (0,2), (0,2), (0,3), (0,5)] 8 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,3), (0,5)] 3 1 node2605 node2610
private theorem node2612 : Cert [(0,2), (0,2), (0,2), (0,2), (0,3), (0,9)] 9 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,3), (0,9)] 5 5 node2604 node2611
private theorem node2613 : Cert [(0,2), (0,2), (0,2), (0,2), (0,8), (0,9)] 11 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,8), (0,9)] 4 3 node2603 node2612
private theorem node2614 : Cert [(0,2), (0,2), (0,2), (0,2), (0,8), (0,9), (14,15)] 12 :=
  combine node2613 (move 14 node4)
private theorem node2615 : Cert [(0,2), (0,2), (0,2), (0,2), (0,8), (0,15), (14,15)] 13 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,8), (0,15), (14,15)] 5 9 node2602 node2614
private theorem node2616 : Cert [(0,3), (0,3), (0,3), (0,3), (0,8), (0,15), (14,15)] 14 :=
  ask [(0,3), (0,3), (0,3), (0,3), (0,8), (0,15), (14,15)] 3 2 node2601 node2615
private theorem node2617 : Cert [(0,3), (0,3), (0,3), (0,8), (0,8), (0,15), (14,15)] 15 :=
  ask [(0,3), (0,3), (0,3), (0,8), (0,8), (0,15), (14,15)] 3 3 node2592 node2616
private theorem node2618 : Cert [(0,3), (0,3), (0,3), (0,15), (0,15), (0,15), (14,15)] 16 :=
  ask [(0,3), (0,3), (0,3), (0,15), (0,15), (0,15), (14,15)] 4 8 node2580 node2617
private theorem node2619 : Cert [(0,5), (0,5), (0,5), (0,15), (0,15), (0,15), (14,15)] 17 :=
  ask [(0,5), (0,5), (0,5), (0,15), (0,15), (0,15), (14,15)] 2 3 node2571 node2618
private theorem node2620 : Cert [(0,0), (0,5), (0,5), (0,5), (0,15), (0,15), (0,15), (14,15)] 17 :=
  combine (point 1) node2619
private theorem node2621 : Cert [(0,5), (0,5), (0,5), (0,5), (0,15), (0,15), (0,15), (14,15)] 18 :=
  ask [(0,5), (0,5), (0,5), (0,5), (0,15), (0,15), (0,15), (14,15)] 0 0 (move 1 node2527) node2620
private theorem node2622 : Cert [(0,0), (0,5), (0,5), (0,5), (0,5), (0,15), (0,15), (0,15), (14,15)] 18 :=
  combine (point 1) node2621
private theorem node2623 : Cert [(0,5), (0,5), (0,5), (0,5), (0,5), (0,15), (0,15), (0,15), (14,15)] 19 :=
  ask [(0,5), (0,5), (0,5), (0,5), (0,5), (0,15), (0,15), (0,15), (14,15)] 0 0 (move 1 node2236) node2622
private theorem node2624 : Cert [(0,7), (0,7), (0,7), (0,7), (0,7), (0,15), (0,15), (0,15), (14,15)] 20 :=
  ask [(0,7), (0,7), (0,7), (0,7), (0,7), (0,15), (0,15), (0,15), (14,15)] 4 5 node2011 node2623
private theorem node2625 : Cert [(0,4), (0,4), (0,4), (4,4), (4,4)] 6 :=
  combine node1068 (move 4 (point 1))
private theorem node2626 : Cert [(0,3), (0,3), (0,3), (3,3), (3,4)] 6 :=
  combine node81 (move 3 node5)
private theorem node2627 : Cert [(0,4), (0,4), (0,4), (3,4), (3,4)] 7 :=
  ask [(0,4), (0,4), (0,4), (3,4), (3,4)] 3 3 node2625 node2626
private theorem node2628 : Cert [(0,4), (0,4), (0,4), (3,4), (3,4), (5,10), (5,10), (5,10), (5,10)] 15 :=
  combine node2627 (move 5 node487)
private theorem node2629 : Cert [(0,3), (0,3), (0,3), (2,3), (3,3), (3,3), (3,9), (3,9), (3,9)] 13 :=
  combine node606 (move 3 node1901)
private theorem node2630 : Cert [(0,2), (0,2), (0,2), (2,2), (2,2), (2,3), (2,9), (2,9), (2,9)] 13 :=
  combine node33 (move 2 node1904)
private theorem node2631 : Cert [(0,3), (0,3), (0,3), (2,3), (2,3), (2,3), (2,9), (2,9), (2,9)] 14 :=
  ask [(0,3), (0,3), (0,3), (2,3), (2,3), (2,3), (2,9), (2,9), (2,9)] 4 2 node2629 node2630
private theorem node2632 : Cert [(0,4), (0,4), (3,4), (4,4), (4,4), (4,10), (4,10), (4,10)] 12 :=
  combine node874 (move 4 node1901)
private theorem node2633 : Cert [(0,3), (0,3), (3,3), (3,3), (3,4), (3,10), (3,10), (3,10)] 13 :=
  combine node79 (move 3 node1904)
private theorem node2634 : Cert [(0,4), (0,4), (3,4), (3,4), (3,4), (3,10), (3,10), (3,10)] 14 :=
  ask [(0,4), (0,4), (3,4), (3,4), (3,4), (3,10), (3,10), (3,10)] 3 3 node2632 node2633
private theorem node2635 : Cert [(0,0), (0,4), (0,4), (3,4), (3,4), (3,4), (3,10), (3,10), (3,10)] 14 :=
  combine (point 1) node2634
private theorem node2636 : Cert [(0,4), (0,4), (0,4), (3,4), (3,4), (3,4), (3,10), (3,10), (3,10)] 15 :=
  ask [(0,4), (0,4), (0,4), (3,4), (3,4), (3,4), (3,10), (3,10), (3,10)] 0 0 (move 1 node2631) node2635
private theorem node2637 : Cert [(0,4), (0,4), (0,4), (3,4), (3,4), (3,10), (3,10), (3,10), (3,10)] 16 :=
  ask [(0,4), (0,4), (0,4), (3,4), (3,4), (3,10), (3,10), (3,10), (3,10)] 5 4 node2628 node2636
private theorem node2638 : Cert [(0,0), (0,8), (0,8), (0,8), (0,8)] 10 :=
  combine (point 1) node907
private theorem node2639 : Cert [(0,2), (0,8), (0,8), (0,8), (0,8)] 11 :=
  ask [(0,2), (0,8), (0,8), (0,8), (0,8)] 0 0 (move 1 node1957) node2638
private theorem node2640 : Cert [(0,0), (0,2), (0,8), (0,8), (0,8), (0,8)] 11 :=
  combine (point 1) node2639
private theorem node2641 : Cert [(0,2), (0,2), (0,2), (2,2), (2,4), (2,10), (2,10), (2,10), (2,10)] 15 :=
  combine node33 (move 2 node2640)
private theorem node2642 : Cert [(0,1), (0,1), (0,1), (0,1), (2,4), (2,10), (2,10), (2,10), (2,10)] 14 :=
  combine node76 (move 2 node2639)
private theorem node2643 : Cert [(0,5), (0,5), (6,9)] 7 :=
  combine node468 (move 6 node43)
private theorem node2644 : Cert [(0,9), (0,9), (6,9)] 8 :=
  ask [(0,9), (0,9), (6,9)] 1 5 node1646 node2643
private theorem node2645 : Cert [(0,9), (0,9), (6,9), (9,9)] 8 :=
  combine node2644 (move 9 (point 1))
private theorem node2646 : Cert [(0,5), (0,5), (6,8)] 7 :=
  combine node468 (move 6 node29)
private theorem node2647 : Cert [(0,8), (0,8), (6,8)] 8 :=
  ask [(0,8), (0,8), (6,8)] 1 5 node1581 node2646
private theorem node2648 : Cert [(0,8), (0,8), (6,8), (8,8)] 8 :=
  combine node2647 (move 8 (point 1))
private theorem node2649 : Cert [(0,4), (0,4), (6,7), (6,7)] 7 :=
  combine node155 (move 6 node6)
private theorem node2650 : Cert [(0,7), (0,7), (6,7), (6,7)] 8 :=
  ask [(0,7), (0,7), (6,7), (6,7)] 1 4 node919 node2649
private theorem node2651 : Cert [(0,8), (0,8), (6,8), (6,8)] 9 :=
  ask [(0,8), (0,8), (6,8), (6,8)] 3 7 node2648 node2650
private theorem node2652 : Cert [(0,9), (0,9), (6,9), (6,9)] 10 :=
  ask [(0,9), (0,9), (6,9), (6,9)] 3 8 node2645 node2651
private theorem node2653 : Cert [(0,0), (0,9), (0,9), (6,9), (6,9)] 10 :=
  combine (point 1) node2652
private theorem node2654 : Cert [(0,0), (0,0), (0,9), (0,9), (6,9), (6,9)] 10 :=
  combine (point 1) node2653
private theorem node2655 : Cert [(0,0), (0,0), (0,0), (0,9), (0,9), (6,9), (6,9)] 10 :=
  combine (point 1) node2654
private theorem node2656 : Cert [(0,1), (0,1), (1,1), (1,1), (1,1), (1,10), (1,10), (7,10), (7,10)] 12 :=
  combine node6 (move 1 node2655)
private theorem node2657 : Cert [(0,5), (0,5), (2,5), (2,5)] 8 :=
  ask [(0,5), (0,5), (2,5), (2,5)] 0 0 (move 1 node809) node816
private theorem node2658 : Cert [(0,7), (0,7), (4,7), (4,7)] 9 :=
  ask [(0,7), (0,7), (4,7), (4,7)] 0 1 (move 2 node2657) node886
private theorem node2659 : Cert [(0,1), (0,1), (3,10), (3,10), (7,10), (7,10)] 11 :=
  combine node6 (move 3 node2658)
private theorem node2660 : Cert [(0,1), (0,1), (0,2), (5,10), (7,10), (7,10)] 9 :=
  combine node60 (move 5 node103)
private theorem node2661 : Cert [(0,1), (1,1), (1,2), (1,4)] 4 :=
  combine node4 (move 1 node558)
private theorem node2662 : Cert [(0,0), (0,0), (0,2), (0,4)] 4 :=
  combine (point 1) node642
private theorem node2663 : Cert [(0,1), (0,1), (0,2), (0,4)] 5 :=
  ask [(0,1), (0,1), (0,2), (0,4)] 1 0 node2661 node2662
private theorem node2664 : Cert [(0,1), (0,1), (0,2), (0,4), (7,10), (7,10)] 9 :=
  combine node2663 (move 7 node79)
private theorem node2665 : Cert [(0,1), (0,1), (0,2), (0,10), (7,10), (7,10)] 10 :=
  ask [(0,1), (0,1), (0,2), (0,10), (7,10), (7,10)] 3 4 node2660 node2664
private theorem node2666 : Cert [(0,1), (0,1), (0,10), (0,10), (7,10), (7,10)] 12 :=
  ask [(0,1), (0,1), (0,10), (0,10), (7,10), (7,10)] 2 2 node2659 node2665
private theorem node2667 : Cert [(0,0), (0,1), (0,1), (0,10), (0,10), (7,10), (7,10)] 12 :=
  combine (point 1) node2666
private theorem node2668 : Cert [(0,0), (0,0), (0,1), (0,1), (0,10), (0,10), (7,10), (7,10)] 12 :=
  combine (point 1) node2667
private theorem node2669 : Cert [(0,0), (0,0), (0,0), (0,1), (0,1), (0,10), (0,10), (7,10), (7,10)] 12 :=
  combine (point 1) node2668
private theorem node2670 : Cert [(0,1), (0,1), (0,1), (0,1), (0,1), (0,10), (0,10), (7,10), (7,10)] 13 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,1), (0,10), (0,10), (7,10), (7,10)] 2 0 node2656 node2669
private theorem node2671 : Cert [(0,0), (0,5), (3,5), (3,5)] 6 :=
  combine (point 1) node591
private theorem node2672 : Cert [(0,0), (0,0), (0,5), (3,5), (3,5)] 6 :=
  combine (point 1) node2671
private theorem node2673 : Cert [(0,0), (0,0), (0,0), (0,5), (3,5), (3,5)] 6 :=
  combine (point 1) node2672
private theorem node2674 : Cert [(0,1), (0,1), (1,1), (1,1), (1,1), (1,6), (4,6), (4,6)] 8 :=
  combine node6 (move 1 node2673)
private theorem node2675 : Cert [(0,1), (0,1), (3,6), (4,6), (4,6)] 7 :=
  combine node6 (move 3 node330)
private theorem node2676 : Cert [(0,1), (0,1), (0,2), (4,6), (4,6)] 6 :=
  combine node60 (move 4 node31)
private theorem node2677 : Cert [(0,1), (0,1), (0,6), (4,6), (4,6)] 8 :=
  ask [(0,1), (0,1), (0,6), (4,6), (4,6)] 2 2 node2675 node2676
private theorem node2678 : Cert [(0,0), (0,1), (0,1), (0,6), (4,6), (4,6)] 8 :=
  combine (point 1) node2677
private theorem node2679 : Cert [(0,0), (0,0), (0,1), (0,1), (0,6), (4,6), (4,6)] 8 :=
  combine (point 1) node2678
private theorem node2680 : Cert [(0,0), (0,0), (0,0), (0,1), (0,1), (0,6), (4,6), (4,6)] 8 :=
  combine (point 1) node2679
private theorem node2681 : Cert [(0,1), (0,1), (0,1), (0,1), (0,1), (0,6), (4,6), (4,6)] 9 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,1), (0,6), (4,6), (4,6)] 2 0 node2674 node2680
private theorem node2682 : Cert [(0,0), (0,0), (0,0), (0,2), (0,2), (0,5)] 6 :=
  combine (point 1) node2102
private theorem node2683 : Cert [(0,1), (0,1), (1,1), (1,1), (1,1), (1,3), (1,3), (1,6)] 8 :=
  combine node6 (move 1 node2682)
private theorem node2684 : Cert [(0,0), (0,1), (0,1), (0,3), (0,3), (0,6)] 8 :=
  combine (point 1) node2117
private theorem node2685 : Cert [(0,0), (0,0), (0,1), (0,1), (0,3), (0,3), (0,6)] 8 :=
  combine (point 1) node2684
private theorem node2686 : Cert [(0,0), (0,0), (0,0), (0,1), (0,1), (0,3), (0,3), (0,6)] 8 :=
  combine (point 1) node2685
private theorem node2687 : Cert [(0,1), (0,1), (0,1), (0,1), (0,1), (0,3), (0,3), (0,6)] 9 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,1), (0,3), (0,3), (0,6)] 2 0 node2683 node2686
private theorem node2688 : Cert [(0,1), (0,1), (0,1), (0,1), (0,1), (0,6), (0,6), (0,6)] 10 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,1), (0,6), (0,6), (0,6)] 6 3 node2681 node2687
private theorem node2689 : Cert [(0,1), (0,1), (0,1), (0,1), (0,1), (0,6), (0,6), (0,6), (8,10)] 12 :=
  combine node2688 (move 8 node29)
private theorem node2690 : Cert [(0,3), (0,3), (0,3), (0,4)] 7 :=
  ask [(0,3), (0,3), (0,3), (0,4)] 0 0 (move 1 node1090) node892
private theorem node2691 : Cert [(0,4), (0,4), (0,4), (0,5)] 8 :=
  ask [(0,4), (0,4), (0,4), (0,5)] 0 0 (move 1 node2690) node2445
private theorem node2692 : Cert [(0,1), (0,1), (0,1), (0,1), (0,1), (2,6), (2,6), (2,6), (2,7)] 11 :=
  combine node963 (move 2 node2691)
private theorem node2693 : Cert [(0,0), (0,0), (0,5), (0,5), (0,6)] 7 :=
  combine (point 1) node2449
private theorem node2694 : Cert [(0,0), (0,0), (0,0), (0,5), (0,5), (0,6)] 7 :=
  combine (point 1) node2693
private theorem node2695 : Cert [(0,1), (0,1), (0,1), (1,1), (1,1), (1,1), (1,6), (1,6), (1,7)] 9 :=
  combine node11 (move 1 node2694)
private theorem node2696 : Cert [(0,1), (0,1), (3,6), (4,6), (4,7)] 8 :=
  combine node6 (move 3 node1152)
private theorem node2697 : Cert [(0,1), (0,1), (0,2), (4,6), (4,7)] 7 :=
  combine node60 (move 4 node208)
private theorem node2698 : Cert [(0,1), (0,1), (0,6), (4,6), (4,7)] 9 :=
  ask [(0,1), (0,1), (0,6), (4,6), (4,7)] 2 2 node2696 node2697
private theorem node2699 : Cert [(0,1), (0,1), (0,3), (0,3), (5,7)] 7 :=
  combine node1201 (move 5 node29)
private theorem node2700 : Cert [(0,1), (1,1), (1,3), (1,3), (1,4)] 6 :=
  combine node4 (move 1 node889)
private theorem node2701 : Cert [(0,0), (0,0), (0,3), (0,3), (0,4)] 6 :=
  combine (point 1) node892
private theorem node2702 : Cert [(0,1), (0,1), (0,3), (0,3), (0,4)] 7 :=
  ask [(0,1), (0,1), (0,3), (0,3), (0,4)] 1 0 node2700 node2701
private theorem node2703 : Cert [(0,1), (0,1), (0,3), (0,3), (0,7)] 8 :=
  ask [(0,1), (0,1), (0,3), (0,3), (0,7)] 4 4 node2699 node2702
private theorem node2704 : Cert [(0,1), (0,1), (0,6), (0,6), (0,7)] 10 :=
  ask [(0,1), (0,1), (0,6), (0,6), (0,7)] 3 3 node2698 node2703
private theorem node2705 : Cert [(0,0), (0,1), (0,1), (0,6), (0,6), (0,7)] 10 :=
  combine (point 1) node2704
private theorem node2706 : Cert [(0,0), (0,0), (0,1), (0,1), (0,6), (0,6), (0,7)] 10 :=
  combine (point 1) node2705
private theorem node2707 : Cert [(0,0), (0,0), (0,0), (0,1), (0,1), (0,6), (0,6), (0,7)] 10 :=
  combine (point 1) node2706
private theorem node2708 : Cert [(0,0), (0,0), (0,0), (0,0), (0,1), (0,1), (0,6), (0,6), (0,7)] 10 :=
  combine (point 1) node2707
private theorem node2709 : Cert [(0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,6), (0,6), (0,7)] 11 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,1), (0,1), (0,6), (0,6), (0,7)] 3 0 node2695 node2708
private theorem node2710 : Cert [(0,1), (0,1), (0,1), (0,1), (0,1), (0,6), (0,6), (0,6), (0,7)] 12 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,1), (0,6), (0,6), (0,6), (0,7)] 5 1 node2692 node2709
private theorem node2711 : Cert [(0,1), (0,1), (0,1), (0,1), (0,1), (0,6), (0,6), (0,6), (0,10)] 13 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,1), (0,6), (0,6), (0,6), (0,10)] 8 7 node2689 node2710
private theorem node2712 : Cert [(0,1), (0,1), (0,1), (0,1), (0,1), (0,10), (0,10), (0,10), (0,10)] 14 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,1), (0,10), (0,10), (0,10), (0,10)] 7 6 node2670 node2711
private theorem node2713 : Cert [(0,1), (0,1), (0,1), (0,1), (0,4), (0,10), (0,10), (0,10), (0,10)] 15 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,4), (0,10), (0,10), (0,10), (0,10)] 4 1 node2642 node2712
private theorem node2714 : Cert [(0,2), (0,2), (0,2), (0,2), (0,4), (0,10), (0,10), (0,10), (0,10)] 16 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,4), (0,10), (0,10), (0,10), (0,10)] 3 1 node2641 node2713
private theorem node2715 : Cert [(0,4), (0,4), (0,4), (0,4), (0,4), (0,10), (0,10), (0,10), (0,10)] 17 :=
  ask [(0,4), (0,4), (0,4), (0,4), (0,4), (0,10), (0,10), (0,10), (0,10)] 3 2 node2637 node2714
private theorem node2716 : Cert [(0,5), (3,5), (3,5), (3,5), (6,11), (6,11), (6,11), (6,11)] 14 :=
  combine node145 (move 6 node487)
private theorem node2717 : Cert [(0,3), (1,3), (1,3), (1,3), (1,3), (5,9), (5,9), (8,9)] 11 :=
  combine node336 (move 5 node874)
private theorem node2718 : Cert [(0,3), (1,3), (1,3), (1,3), (1,3), (1,4), (7,9)] 9 :=
  combine node1108 (move 7 node29)
private theorem node2719 : Cert [(0,3), (1,3), (1,3), (1,3), (1,3), (1,4), (5,6)] 8 :=
  combine node1108 (move 5 node4)
private theorem node2720 : Cert [(0,3), (1,3), (1,3), (1,3), (3,3), (3,4), (3,4)] 7 :=
  combine node54 (move 3 node6)
private theorem node2721 : Cert [(0,2), (1,2), (1,2), (1,2), (1,2), (1,4), (4,4)] 6 :=
  combine node630 (move 4 (point 1))
private theorem node2722 : Cert [(0,2), (1,2), (1,2), (2,2)] 3 :=
  combine node129 (move 2 (point 1))
private theorem node2723 : Cert [(0,2), (1,2), (1,2), (2,2), (2,2)] 3 :=
  combine node2722 (move 2 (point 1))
private theorem node2724 : Cert [(0,2), (1,2), (1,2), (2,2), (2,2), (2,3), (2,3)] 5 :=
  combine node2723 (move 2 node6)
private theorem node2725 : Cert [(0,1), (1,1), (1,1), (1,1), (1,2), (1,3), (1,3)] 5 :=
  combine node75 (move 1 node270)
private theorem node2726 : Cert [(0,2), (1,2), (1,2), (1,2), (1,2), (1,3), (1,3)] 6 :=
  ask [(0,2), (1,2), (1,2), (1,2), (1,2), (1,3), (1,3)] 3 1 node2724 node2725
private theorem node2727 : Cert [(0,2), (1,2), (1,2), (1,2), (1,2), (1,4), (1,4)] 7 :=
  ask [(0,2), (1,2), (1,2), (1,2), (1,2), (1,4), (1,4)] 6 3 node2721 node2726
private theorem node2728 : Cert [(0,3), (1,3), (1,3), (1,3), (1,3), (1,4), (1,4)] 8 :=
  ask [(0,3), (1,3), (1,3), (1,3), (1,3), (1,4), (1,4)] 4 2 node2720 node2727
private theorem node2729 : Cert [(0,3), (1,3), (1,3), (1,3), (1,3), (1,4), (1,6)] 9 :=
  ask [(0,3), (1,3), (1,3), (1,3), (1,3), (1,4), (1,6)] 6 4 node2719 node2728
private theorem node2730 : Cert [(0,3), (1,3), (1,3), (1,3), (1,3), (1,4), (1,9)] 10 :=
  ask [(0,3), (1,3), (1,3), (1,3), (1,3), (1,4), (1,9)] 6 6 node2718 node2729
private theorem node2731 : Cert [(0,3), (1,3), (1,3), (1,3), (1,3), (1,4), (1,9), (9,9)] 10 :=
  combine node2730 (move 9 (point 1))
private theorem node2732 : Cert [(0,3), (1,3), (1,3), (1,3), (1,3), (1,4), (6,8)] 9 :=
  combine node1108 (move 6 node29)
private theorem node2733 : Cert [(0,3), (1,3), (1,3), (1,3), (3,3), (3,4), (3,5)] 8 :=
  combine node53 (move 3 node67)
private theorem node2734 : Cert [(0,2), (1,2), (1,2), (1,2), (1,2), (3,4), (3,5)] 7 :=
  combine node28 (move 3 node66)
private theorem node2735 : Cert [(0,0), (0,0), (0,0), (0,3)] 2 :=
  combine (point 1) node561
private theorem node2736 : Cert [(0,2), (1,2), (1,2), (2,2), (2,2), (2,2), (2,5)] 5 :=
  combine node129 (move 2 node2735)
private theorem node2737 : Cert [(0,0), (0,0), (0,0), (0,1), (0,1), (0,4)] 4 :=
  combine (point 1) node2194
private theorem node2738 : Cert [(0,1), (1,1), (1,1), (1,1), (1,2), (1,2), (1,5)] 5 :=
  combine node4 (move 1 node2737)
private theorem node2739 : Cert [(0,2), (1,2), (1,2), (1,2), (1,2), (1,2), (1,5)] 6 :=
  ask [(0,2), (1,2), (1,2), (1,2), (1,2), (1,2), (1,5)] 3 1 node2736 node2738
private theorem node2740 : Cert [(0,2), (1,2), (1,2), (1,2), (1,2), (1,4), (1,5)] 8 :=
  ask [(0,2), (1,2), (1,2), (1,2), (1,2), (1,4), (1,5)] 5 2 node2734 node2739
private theorem node2741 : Cert [(0,3), (1,3), (1,3), (1,3), (1,3), (1,4), (1,5)] 9 :=
  ask [(0,3), (1,3), (1,3), (1,3), (1,3), (1,4), (1,5)] 4 2 node2733 node2740
private theorem node2742 : Cert [(0,3), (1,3), (1,3), (1,3), (1,3), (1,4), (1,8)] 10 :=
  ask [(0,3), (1,3), (1,3), (1,3), (1,3), (1,4), (1,8)] 6 5 node2732 node2741
private theorem node2743 : Cert [(0,3), (1,3), (1,3), (1,3), (1,3), (1,4), (1,8), (8,8)] 10 :=
  combine node2742 (move 8 (point 1))
private theorem node2744 : Cert [(0,3), (1,3), (1,3), (1,3), (1,3), (1,4), (1,9), (8,9)] 11 :=
  ask [(0,3), (1,3), (1,3), (1,3), (1,3), (1,4), (1,9), (8,9)] 7 8 node2731 node2743
private theorem node2745 : Cert [(0,3), (1,3), (1,3), (1,3), (1,3), (1,9), (1,9), (8,9)] 12 :=
  ask [(0,3), (1,3), (1,3), (1,3), (1,3), (1,9), (1,9), (8,9)] 5 4 node2717 node2744
private theorem node2746 : Cert [(0,3), (1,3), (1,3), (1,3), (1,3), (4,7), (4,7), (4,7)] 11 :=
  combine node336 (move 4 node81)
private theorem node2747 : Cert [(0,3), (1,3), (1,3), (1,3), (3,3), (3,3), (3,7), (3,7)] 10 :=
  combine node53 (move 3 node1352)
private theorem node2748 : Cert [(0,2), (1,2), (1,2), (1,2), (1,2), (1,3), (4,7), (4,7)] 9 :=
  combine node72 (move 4 node79)
private theorem node2749 : Cert [(0,2), (1,2), (1,2), (2,2), (2,2), (2,3), (2,3), (2,7)] 8 :=
  combine node129 (move 2 node2024)
private theorem node2750 : Cert [(0,1), (0,2), (2,2), (2,6)] 6 :=
  combine node66 (move 2 node154)
private theorem node2751 : Cert [(0,1), (0,2), (0,2), (0,6)] 7 :=
  ask [(0,1), (0,2), (0,2), (0,6)] 2 1 node2750 node689
private theorem node2752 : Cert [(0,0), (0,1), (0,2), (0,2), (0,6)] 7 :=
  combine (point 1) node2751
private theorem node2753 : Cert [(0,0), (0,0), (0,1), (0,2), (0,2), (0,6)] 7 :=
  combine (point 1) node2752
private theorem node2754 : Cert [(0,0), (0,0), (0,0), (0,1), (0,2), (0,2), (0,6)] 7 :=
  combine (point 1) node2753
private theorem node2755 : Cert [(0,1), (1,1), (1,1), (1,1), (1,2), (1,3), (1,3), (1,7)] 8 :=
  combine node4 (move 1 node2754)
private theorem node2756 : Cert [(0,2), (1,2), (1,2), (1,2), (1,2), (1,3), (1,3), (1,7)] 9 :=
  ask [(0,2), (1,2), (1,2), (1,2), (1,2), (1,3), (1,3), (1,7)] 3 1 node2749 node2755
private theorem node2757 : Cert [(0,2), (1,2), (1,2), (1,2), (1,2), (1,3), (1,7), (1,7)] 10 :=
  ask [(0,2), (1,2), (1,2), (1,2), (1,2), (1,3), (1,7), (1,7)] 6 3 node2748 node2756
private theorem node2758 : Cert [(0,3), (1,3), (1,3), (1,3), (1,3), (1,3), (1,7), (1,7)] 11 :=
  ask [(0,3), (1,3), (1,3), (1,3), (1,3), (1,3), (1,7), (1,7)] 4 2 node2747 node2757
private theorem node2759 : Cert [(0,3), (1,3), (1,3), (1,3), (1,3), (1,7), (1,7), (1,7)] 12 :=
  ask [(0,3), (1,3), (1,3), (1,3), (1,3), (1,7), (1,7), (1,7)] 5 3 node2746 node2758
private theorem node2760 : Cert [(0,3), (1,3), (1,3), (1,3), (1,3), (1,9), (1,9), (1,9)] 13 :=
  ask [(0,3), (1,3), (1,3), (1,3), (1,3), (1,9), (1,9), (1,9)] 7 7 node2745 node2759
private theorem node2761 : Cert [(0,2), (0,2), (0,2), (0,2), (4,8), (4,8), (7,8)] 10 :=
  combine node77 (move 4 node874)
private theorem node2762 : Cert [(0,2), (0,2), (0,2), (2,2), (2,3), (2,8), (7,8)] 9 :=
  combine node739 (move 2 node490)
private theorem node2763 : Cert [(0,1), (0,1), (0,1), (0,1), (0,3), (5,8), (7,8)] 8 :=
  combine node628 (move 5 node46)
private theorem node2764 : Cert [(0,1), (0,1), (0,1), (0,1), (2,3), (2,4)] 6 :=
  combine node76 (move 2 node66)
private theorem node2765 : Cert [(0,1), (0,1), (1,1), (1,1), (1,1), (1,4)] 4 :=
  combine node6 (move 1 node2735)
private theorem node2766 : Cert [(0,1), (0,1), (0,1), (0,1), (0,1), (0,4)] 5 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,1), (0,4)] 2 0 node2765 node2737
private theorem node2767 : Cert [(0,1), (0,1), (0,1), (0,1), (0,3), (0,4)] 7 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,3), (0,4)] 4 1 node2764 node2766
private theorem node2768 : Cert [(0,1), (0,1), (0,1), (0,1), (0,3), (0,4), (7,8)] 8 :=
  combine node2767 (move 7 node4)
private theorem node2769 : Cert [(0,1), (0,1), (0,1), (0,1), (0,3), (0,8), (7,8)] 9 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,3), (0,8), (7,8)] 5 4 node2763 node2768
private theorem node2770 : Cert [(0,2), (0,2), (0,2), (0,2), (0,3), (0,8), (7,8)] 10 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,3), (0,8), (7,8)] 3 1 node2762 node2769
private theorem node2771 : Cert [(0,2), (0,2), (0,2), (0,2), (0,8), (0,8), (7,8)] 11 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,8), (0,8), (7,8)] 4 3 node2761 node2770
private theorem node2772 : Cert [(0,2), (0,2), (0,2), (2,2), (2,6), (2,6), (2,6)] 10 :=
  combine node33 (move 2 node482)
private theorem node2773 : Cert [(0,0), (0,0), (0,5), (3,5)] 5 :=
  combine (point 1) node1321
private theorem node2774 : Cert [(0,1), (0,1), (1,1), (1,1), (1,6), (4,6)] 7 :=
  combine node6 (move 1 node2773)
private theorem node2775 : Cert [(0,0), (0,1), (0,6), (4,6)] 6 :=
  combine (point 1) node1322
private theorem node2776 : Cert [(0,0), (0,0), (0,1), (0,6), (4,6)] 6 :=
  combine (point 1) node2775
private theorem node2777 : Cert [(0,0), (0,0), (0,0), (0,1), (0,6), (4,6)] 6 :=
  combine (point 1) node2776
private theorem node2778 : Cert [(0,1), (0,1), (0,1), (0,1), (0,6), (4,6)] 8 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,6), (4,6)] 2 0 node2774 node2777
private theorem node2779 : Cert [(0,1), (0,1), (0,1), (0,1), (0,6), (4,6), (6,6)] 8 :=
  combine node2778 (move 6 (point 1))
private theorem node2780 : Cert [(0,1), (0,1), (0,1), (0,1), (3,5), (4,5), (4,5)] 6 :=
  combine node76 (move 3 node129)
private theorem node2781 : Cert [(0,1), (0,1), (0,1), (0,1), (0,2), (4,5), (4,5)] 6 :=
  combine node70 (move 4 node6)
private theorem node2782 : Cert [(0,1), (0,1), (0,1), (0,1), (0,5), (4,5), (4,5)] 7 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,5), (4,5), (4,5)] 4 2 node2780 node2781
private theorem node2783 : Cert [(0,1), (0,1), (0,1), (0,1), (0,6), (4,6), (4,6)] 9 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,6), (4,6), (4,6)] 6 5 node2779 node2782
private theorem node2784 : Cert [(0,1), (0,1), (1,1), (1,1), (1,3), (1,3), (1,6)] 8 :=
  combine node6 (move 1 node2102)
private theorem node2785 : Cert [(0,0), (0,0), (0,0), (0,1), (0,3), (0,3), (0,6)] 8 :=
  combine (point 1) node2107
private theorem node2786 : Cert [(0,1), (0,1), (0,1), (0,1), (0,3), (0,3), (0,6)] 9 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,3), (0,3), (0,6)] 2 0 node2784 node2785
private theorem node2787 : Cert [(0,1), (0,1), (0,1), (0,1), (0,6), (0,6), (0,6)] 10 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,6), (0,6), (0,6)] 5 3 node2783 node2786
private theorem node2788 : Cert [(0,2), (0,2), (0,2), (0,2), (0,6), (0,6), (0,6)] 11 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,6), (0,6), (0,6)] 3 1 node2772 node2787
private theorem node2789 : Cert [(0,2), (0,2), (0,2), (0,2), (0,8), (0,8), (0,8)] 12 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,8), (0,8), (0,8)] 6 6 node2771 node2788
private theorem node2790 : Cert [(0,1), (3,5), (3,5), (3,5), (3,5), (3,11), (3,11), (3,11)] 13 :=
  combine node4 (move 3 node2789)
private theorem node2791 : Cert [(0,5), (3,5), (3,5), (3,5), (3,5), (3,11), (3,11), (3,11)] 14 :=
  ask [(0,5), (3,5), (3,5), (3,5), (3,5), (3,11), (3,11), (3,11)] 0 1 (move 2 node2760) node2790
private theorem node2792 : Cert [(0,5), (3,5), (3,5), (3,5), (3,11), (3,11), (3,11), (3,11)] 15 :=
  ask [(0,5), (3,5), (3,5), (3,5), (3,11), (3,11), (3,11), (3,11)] 4 5 node2716 node2791
private theorem node2793 : Cert [(0,2), (0,2), (3,8), (3,8), (3,8), (3,8)] 11 :=
  combine node31 (move 3 node487)
private theorem node2794 : Cert [(0,2), (0,2), (2,2), (2,8), (2,8), (2,8)] 10 :=
  combine node31 (move 2 node497)
private theorem node2795 : Cert [(0,0), (0,7), (5,7), (6,7)] 6 :=
  combine (point 1) node997
private theorem node2796 : Cert [(0,0), (0,0), (0,7), (5,7), (6,7)] 6 :=
  combine (point 1) node2795
private theorem node2797 : Cert [(0,1), (1,1), (1,1), (1,8), (6,8), (7,8)] 7 :=
  combine node4 (move 1 node2796)
private theorem node2798 : Cert [(0,1), (4,8), (6,8), (7,8)] 6 :=
  combine node4 (move 4 node673)
private theorem node2799 : Cert [(0,1), (0,3), (6,8), (7,8)] 6 :=
  combine node557 (move 6 node21)
private theorem node2800 : Cert [(0,1), (0,8), (6,8), (7,8)] 7 :=
  ask [(0,1), (0,8), (6,8), (7,8)] 1 3 node2798 node2799
private theorem node2801 : Cert [(0,0), (0,1), (0,8), (6,8), (7,8)] 7 :=
  combine (point 1) node2800
private theorem node2802 : Cert [(0,0), (0,0), (0,1), (0,8), (6,8), (7,8)] 7 :=
  combine (point 1) node2801
private theorem node2803 : Cert [(0,1), (0,1), (0,1), (0,8), (6,8), (7,8)] 8 :=
  ask [(0,1), (0,1), (0,1), (0,8), (6,8), (7,8)] 1 0 node2797 node2802
private theorem node2804 : Cert [(0,1), (0,1), (0,1), (0,5), (0,5), (7,8)] 8 :=
  combine node1360 (move 7 node4)
private theorem node2805 : Cert [(0,1), (0,1), (0,1), (0,8), (0,8), (7,8)] 9 :=
  ask [(0,1), (0,1), (0,1), (0,8), (0,8), (7,8)] 4 5 node2803 node2804
private theorem node2806 : Cert [(0,0), (0,0), (0,5), (0,5), (0,5)] 7 :=
  combine (point 1) node486
private theorem node2807 : Cert [(0,1), (1,1), (1,1), (1,6), (1,6), (1,6)] 8 :=
  combine node4 (move 1 node2806)
private theorem node2808 : Cert [(0,0), (0,1), (0,6), (0,6), (0,6)] 8 :=
  combine (point 1) node905
private theorem node2809 : Cert [(0,0), (0,0), (0,1), (0,6), (0,6), (0,6)] 8 :=
  combine (point 1) node2808
private theorem node2810 : Cert [(0,1), (0,1), (0,1), (0,6), (0,6), (0,6)] 9 :=
  ask [(0,1), (0,1), (0,1), (0,6), (0,6), (0,6)] 1 0 node2807 node2809
private theorem node2811 : Cert [(0,1), (0,1), (0,1), (0,8), (0,8), (0,8)] 10 :=
  ask [(0,1), (0,1), (0,1), (0,8), (0,8), (0,8)] 5 6 node2805 node2810
private theorem node2812 : Cert [(0,2), (0,2), (0,2), (0,8), (0,8), (0,8)] 11 :=
  ask [(0,2), (0,2), (0,2), (0,8), (0,8), (0,8)] 2 1 node2794 node2811
private theorem node2813 : Cert [(0,2), (0,2), (0,8), (0,8), (0,8), (0,8)] 12 :=
  ask [(0,2), (0,2), (0,8), (0,8), (0,8), (0,8)] 2 2 node2793 node2812
private theorem node2814 : Cert [(0,2), (0,2), (3,5), (3,5), (3,11), (3,11), (3,11), (3,11)] 15 :=
  combine node31 (move 3 node2813)
private theorem node2815 : Cert [(0,5), (0,5), (3,5), (3,5), (3,11), (3,11), (3,11), (3,11)] 16 :=
  ask [(0,5), (0,5), (3,5), (3,5), (3,11), (3,11), (3,11), (3,11)] 1 2 node2792 node2814
private theorem node2816 : Cert [(0,3), (3,9), (3,9), (3,9), (3,9)] 11 :=
  combine node43 (move 3 node498)
private theorem node2817 : Cert [(0,2), (0,2), (5,9), (7,9), (8,9)] 8 :=
  combine node31 (move 5 node673)
private theorem node2818 : Cert [(0,2), (0,2), (0,4), (7,9), (8,9)] 8 :=
  combine node643 (move 7 node21)
private theorem node2819 : Cert [(0,2), (0,2), (0,9), (7,9), (8,9)] 9 :=
  ask [(0,2), (0,2), (0,9), (7,9), (8,9)] 2 4 node2817 node2818
private theorem node2820 : Cert [(0,2), (0,2), (0,6), (0,6), (8,9)] 9 :=
  combine node695 (move 8 node4)
private theorem node2821 : Cert [(0,2), (0,2), (0,9), (0,9), (8,9)] 10 :=
  ask [(0,2), (0,2), (0,9), (0,9), (8,9)] 3 6 node2819 node2820
private theorem node2822 : Cert [(0,2), (0,2), (3,7), (3,7), (3,7)] 9 :=
  combine node31 (move 3 node233)
private theorem node2823 : Cert [(0,2), (0,2), (2,2), (2,7), (2,7)] 8 :=
  combine node31 (move 2 node484)
private theorem node2824 : Cert [(0,1), (0,1), (0,1), (3,7), (3,7)] 7 :=
  combine node11 (move 3 node155)
private theorem node2825 : Cert [(0,1), (0,1), (0,1), (0,2), (5,7)] 6 :=
  combine node2200 (move 5 node29)
private theorem node2826 : Cert [(0,1), (0,1), (0,1), (0,2), (0,7)] 7 :=
  ask [(0,1), (0,1), (0,1), (0,2), (0,7)] 4 4 node2825 node2364
private theorem node2827 : Cert [(0,1), (0,1), (0,1), (0,7), (0,7)] 8 :=
  ask [(0,1), (0,1), (0,1), (0,7), (0,7)] 3 2 node2824 node2826
private theorem node2828 : Cert [(0,2), (0,2), (0,2), (0,7), (0,7)] 9 :=
  ask [(0,2), (0,2), (0,2), (0,7), (0,7)] 2 1 node2823 node2827
private theorem node2829 : Cert [(0,2), (0,2), (0,7), (0,7), (0,7)] 10 :=
  ask [(0,2), (0,2), (0,7), (0,7), (0,7)] 2 2 node2822 node2828
private theorem node2830 : Cert [(0,2), (0,2), (0,9), (0,9), (0,9)] 11 :=
  ask [(0,2), (0,2), (0,9), (0,9), (0,9)] 4 7 node2821 node2829
private theorem node2831 : Cert [(0,3), (0,9), (0,9), (0,9), (0,9)] 12 :=
  ask [(0,3), (0,9), (0,9), (0,9), (0,9)] 1 2 node2816 node2830
private theorem node2832 : Cert [(0,0), (0,3), (0,9), (0,9), (0,9), (0,9)] 12 :=
  combine (point 1) node2831
private theorem node2833 : Cert [(0,2), (0,2), (2,2), (2,5), (2,11), (2,11), (2,11), (2,11)] 15 :=
  combine node31 (move 2 node2832)
private theorem node2834 : Cert [(0,1), (0,1), (0,1), (0,5), (5,11), (5,11), (8,11), (8,11)] 13 :=
  combine node436 (move 5 node148)
private theorem node2835 : Cert [(0,1), (0,1), (0,1), (2,4), (2,4), (2,11), (8,11), (8,11)] 12 :=
  combine node11 (move 2 node829)
private theorem node2836 : Cert [(0,1), (0,1), (0,1), (0,1), (0,4), (6,11), (8,11), (8,11)] 11 :=
  combine node2136 (move 6 node103)
private theorem node2837 : Cert [(0,0), (0,0), (0,3), (0,4)] 4 :=
  combine (point 1) node890
private theorem node2838 : Cert [(0,1), (0,1), (1,1), (1,1), (1,4), (1,5)] 6 :=
  combine node6 (move 1 node2837)
private theorem node2839 : Cert [(0,0), (0,1), (0,4), (0,5)] 6 :=
  combine (point 1) node2000
private theorem node2840 : Cert [(0,0), (0,0), (0,1), (0,4), (0,5)] 6 :=
  combine (point 1) node2839
private theorem node2841 : Cert [(0,0), (0,0), (0,0), (0,1), (0,4), (0,5)] 6 :=
  combine (point 1) node2840
private theorem node2842 : Cert [(0,1), (0,1), (0,1), (0,1), (0,4), (0,5)] 7 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,4), (0,5)] 2 0 node2838 node2841
private theorem node2843 : Cert [(0,1), (0,1), (0,1), (0,1), (0,4), (0,5), (8,11), (8,11)] 11 :=
  combine node2842 (move 8 node79)
private theorem node2844 : Cert [(0,1), (0,1), (0,1), (0,1), (0,4), (0,11), (8,11), (8,11)] 12 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,4), (0,11), (8,11), (8,11)] 5 5 node2836 node2843
private theorem node2845 : Cert [(0,1), (0,1), (0,1), (0,4), (0,4), (0,11), (8,11), (8,11)] 13 :=
  ask [(0,1), (0,1), (0,1), (0,4), (0,4), (0,11), (8,11), (8,11)] 3 1 node2835 node2844
private theorem node2846 : Cert [(0,1), (0,1), (0,1), (0,5), (0,11), (0,11), (8,11), (8,11)] 14 :=
  ask [(0,1), (0,1), (0,1), (0,5), (0,11), (0,11), (8,11), (8,11)] 4 4 node2834 node2845
private theorem node2847 : Cert [(0,2), (0,4), (0,4), (0,4)] 7 :=
  ask [(0,2), (0,4), (0,4), (0,4)] 0 0 (move 1 node1250) node482
private theorem node2848 : Cert [(0,3), (0,5), (0,5), (0,5)] 8 :=
  ask [(0,3), (0,5), (0,5), (0,5)] 0 0 (move 1 node2847) node486
private theorem node2849 : Cert [(0,3), (0,5), (0,5), (0,5), (7,9)] 10 :=
  combine node2848 (move 7 node29)
private theorem node2850 : Cert [(0,0), (0,3), (0,3), (0,3), (0,4)] 7 :=
  combine (point 1) node2690
private theorem node2851 : Cert [(0,1), (0,3), (0,3), (0,3), (0,4)] 8 :=
  ask [(0,1), (0,3), (0,3), (0,3), (0,4)] 0 0 (move 1 node1104) node2850
private theorem node2852 : Cert [(0,0), (0,4), (0,4), (0,4), (0,5)] 8 :=
  combine (point 1) node2691
private theorem node2853 : Cert [(0,2), (0,4), (0,4), (0,4), (0,5)] 9 :=
  ask [(0,2), (0,4), (0,4), (0,4), (0,5)] 0 0 (move 1 node2851) node2852
private theorem node2854 : Cert [(0,5), (0,5), (0,5), (0,6)] 9 :=
  ask [(0,5), (0,5), (0,5), (0,6)] 0 0 (move 1 node2691) node2449
private theorem node2855 : Cert [(0,0), (0,5), (0,5), (0,5), (0,6)] 9 :=
  combine (point 1) node2854
private theorem node2856 : Cert [(0,3), (0,5), (0,5), (0,5), (0,6)] 10 :=
  ask [(0,3), (0,5), (0,5), (0,5), (0,6)] 0 0 (move 1 node2853) node2855
private theorem node2857 : Cert [(0,3), (0,5), (0,5), (0,5), (0,9)] 11 :=
  ask [(0,3), (0,5), (0,5), (0,5), (0,9)] 4 6 node2849 node2856
private theorem node2858 : Cert [(0,1), (0,1), (0,1), (2,5), (2,7), (2,7), (2,7), (2,11)] 13 :=
  combine node11 (move 2 node2857)
private theorem node2859 : Cert [(0,0), (1,2), (1,2), (1,6)] 5 :=
  combine (point 1) (move 1 node441)
private theorem node2860 : Cert [(0,2), (1,2), (1,2), (1,6)] 6 :=
  ask [(0,2), (1,2), (1,2), (1,6)] 0 0 (move 1 node436) node2859
private theorem node2861 : Cert [(0,1), (3,4), (3,4), (3,8)] 6 :=
  combine node4 (move 3 node441)
private theorem node2862 : Cert [(0,4), (3,4), (3,4), (3,8)] 7 :=
  ask [(0,4), (3,4), (3,4), (3,8)] 0 1 (move 2 node2860) node2861
private theorem node2863 : Cert [(0,2), (0,2), (3,4), (3,8)] 7 :=
  combine node31 (move 3 node433)
private theorem node2864 : Cert [(0,4), (0,4), (3,4), (3,8)] 8 :=
  ask [(0,4), (0,4), (3,4), (3,8)] 1 2 node2862 node2863
private theorem node2865 : Cert [(0,1), (0,1), (0,1), (0,1), (3,7), (3,7), (6,7), (6,11)] 11 :=
  combine node76 (move 3 node2864)
private theorem node2866 : Cert [(0,1), (0,1), (1,1), (1,1), (1,2), (1,7)] 6 :=
  combine node6 (move 1 node688)
private theorem node2867 : Cert [(0,0), (0,0), (0,0), (0,1), (0,2), (0,7)] 6 :=
  combine (point 1) node2051
private theorem node2868 : Cert [(0,1), (0,1), (0,1), (0,1), (0,2), (0,7)] 7 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,2), (0,7)] 2 0 node2866 node2867
private theorem node2869 : Cert [(0,1), (0,1), (0,1), (0,1), (0,2), (0,7), (7,7), (7,11)] 10 :=
  combine node2868 (move 7 node154)
private theorem node2870 : Cert [(0,0), (0,1), (0,2), (0,6)] 6 :=
  combine (point 1) node862
private theorem node2871 : Cert [(0,0), (0,0), (0,1), (0,2), (0,6)] 6 :=
  combine (point 1) node2870
private theorem node2872 : Cert [(0,0), (0,0), (0,0), (0,1), (0,2), (0,6)] 6 :=
  combine (point 1) node2871
private theorem node2873 : Cert [(0,1), (0,1), (0,1), (0,1), (0,2), (0,6)] 7 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,2), (0,6)] 2 0 node2064 node2872
private theorem node2874 : Cert [(0,1), (0,1), (0,1), (0,1), (0,2), (0,6), (6,6), (6,11)] 10 :=
  combine node2873 (move 6 node258)
private theorem node2875 : Cert [(0,1), (0,1), (0,1), (0,1), (0,2), (0,7), (6,7), (6,11)] 11 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,2), (0,7), (6,7), (6,11)] 6 6 node2869 node2874
private theorem node2876 : Cert [(0,1), (0,1), (0,1), (0,1), (0,7), (0,7), (6,7), (6,11)] 12 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,7), (0,7), (6,7), (6,11)] 4 2 node2865 node2875
private theorem node2877 : Cert [(0,1), (0,1), (0,1), (0,1), (0,5), (0,5), (0,5), (8,11)] 11 :=
  combine node2487 (move 8 node43)
private theorem node2878 : Cert [(0,1), (0,1), (0,1), (0,1), (0,5), (0,5), (0,5), (6,7)] 10 :=
  combine node2487 (move 6 node4)
private theorem node2879 : Cert [(0,0), (0,0), (0,4), (0,4), (0,4), (0,4)] 7 :=
  combine (point 1) node1407
private theorem node2880 : Cert [(0,1), (0,1), (1,1), (1,1), (1,5), (1,5), (1,5), (1,5)] 9 :=
  combine node6 (move 1 node2879)
private theorem node2881 : Cert [(0,0), (0,5), (0,5), (0,5), (0,5)] 8 :=
  combine (point 1) node487
private theorem node2882 : Cert [(0,1), (0,5), (0,5), (0,5), (0,5)] 9 :=
  ask [(0,1), (0,5), (0,5), (0,5), (0,5)] 0 0 (move 1 node1407) node2881
private theorem node2883 : Cert [(0,0), (0,1), (0,5), (0,5), (0,5), (0,5)] 9 :=
  combine (point 1) node2882
private theorem node2884 : Cert [(0,0), (0,0), (0,1), (0,5), (0,5), (0,5), (0,5)] 9 :=
  combine (point 1) node2883
private theorem node2885 : Cert [(0,0), (0,0), (0,0), (0,1), (0,5), (0,5), (0,5), (0,5)] 9 :=
  combine (point 1) node2884
private theorem node2886 : Cert [(0,1), (0,1), (0,1), (0,1), (0,5), (0,5), (0,5), (0,5)] 10 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,5), (0,5), (0,5), (0,5)] 2 0 node2880 node2885
private theorem node2887 : Cert [(0,1), (0,1), (0,1), (0,1), (0,5), (0,5), (0,5), (0,7)] 11 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,5), (0,5), (0,5), (0,7)] 7 5 node2878 node2886
private theorem node2888 : Cert [(0,1), (0,1), (0,1), (0,1), (0,5), (0,5), (0,5), (0,11)] 12 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,5), (0,5), (0,5), (0,11)] 7 7 node2877 node2887
private theorem node2889 : Cert [(0,1), (0,1), (0,1), (0,1), (0,7), (0,7), (0,7), (0,11)] 13 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,7), (0,7), (0,7), (0,11)] 6 5 node2876 node2888
private theorem node2890 : Cert [(0,1), (0,1), (0,1), (0,5), (0,7), (0,7), (0,7), (0,11)] 14 :=
  ask [(0,1), (0,1), (0,1), (0,5), (0,7), (0,7), (0,7), (0,11)] 3 1 node2858 node2889
private theorem node2891 : Cert [(0,1), (0,1), (0,1), (0,5), (0,11), (0,11), (0,11), (0,11)] 15 :=
  ask [(0,1), (0,1), (0,1), (0,5), (0,11), (0,11), (0,11), (0,11)] 6 7 node2846 node2890
private theorem node2892 : Cert [(0,2), (0,2), (0,2), (0,5), (0,11), (0,11), (0,11), (0,11)] 16 :=
  ask [(0,2), (0,2), (0,2), (0,5), (0,11), (0,11), (0,11), (0,11)] 2 1 node2833 node2891
private theorem node2893 : Cert [(0,5), (0,5), (0,5), (0,5), (0,11), (0,11), (0,11), (0,11)] 17 :=
  ask [(0,5), (0,5), (0,5), (0,5), (0,11), (0,11), (0,11), (0,11)] 2 2 node2815 node2892
private theorem node2894 : Cert [(0,0), (0,5), (0,5), (0,5), (0,5), (0,11), (0,11), (0,11), (0,11)] 17 :=
  combine (point 1) node2893
private theorem node2895 : Cert [(0,5), (0,5), (0,5), (0,5), (0,5), (0,11), (0,11), (0,11), (0,11)] 18 :=
  ask [(0,5), (0,5), (0,5), (0,5), (0,5), (0,11), (0,11), (0,11), (0,11)] 0 0 (move 1 node2715) node2894
private theorem node2896 : Cert [(0,6), (5,6), (5,6), (7,12), (7,12), (7,12), (7,12)] 13 :=
  combine node227 (move 7 node487)
private theorem node2897 : Cert [(0,3), (2,3), (3,3), (3,3), (3,9), (3,9), (3,9)] 10 :=
  combine node46 (move 3 node1901)
private theorem node2898 : Cert [(0,2), (2,2), (2,2), (2,3), (2,9), (2,9), (2,9)] 11 :=
  combine node29 (move 2 node1904)
private theorem node2899 : Cert [(0,3), (2,3), (2,3), (2,3), (2,9), (2,9), (2,9)] 12 :=
  ask [(0,3), (2,3), (2,3), (2,3), (2,9), (2,9), (2,9)] 2 2 node2897 node2898
private theorem node2900 : Cert [(0,1), (1,1), (1,1), (1,7), (1,7), (1,7)] 8 :=
  combine node4 (move 1 node1901)
private theorem node2901 : Cert [(0,1), (0,1), (0,1), (0,7), (0,7), (0,7)] 10 :=
  ask [(0,1), (0,1), (0,1), (0,7), (0,7), (0,7)] 1 0 node2900 node1904
private theorem node2902 : Cert [(0,2), (5,6), (5,6), (5,6), (5,12), (5,12), (5,12)] 12 :=
  combine node29 (move 5 node2901)
private theorem node2903 : Cert [(0,6), (5,6), (5,6), (5,6), (5,12), (5,12), (5,12)] 13 :=
  ask [(0,6), (5,6), (5,6), (5,6), (5,12), (5,12), (5,12)] 0 2 (move 3 node2899) node2902
private theorem node2904 : Cert [(0,6), (5,6), (5,6), (5,12), (5,12), (5,12), (5,12)] 14 :=
  ask [(0,6), (5,6), (5,6), (5,12), (5,12), (5,12), (5,12)] 3 6 node2896 node2903
private theorem node2905 : Cert [(0,4), (4,4), (4,6), (4,12), (4,12), (4,12), (4,12)] 14 :=
  combine node105 (move 4 node2640)
private theorem node2906 : Cert [(0,6), (4,6), (4,6), (4,12), (4,12), (4,12), (4,12)] 15 :=
  ask [(0,6), (4,6), (4,6), (4,12), (4,12), (4,12), (4,12)] 1 4 node2904 node2905
private theorem node2907 : Cert [(0,3), (0,3), (4,6), (4,12), (4,12), (4,12), (4,12)] 15 :=
  combine node79 (move 4 node2639)
private theorem node2908 : Cert [(0,6), (0,6), (4,6), (4,12), (4,12), (4,12), (4,12)] 16 :=
  ask [(0,6), (0,6), (4,6), (4,12), (4,12), (4,12), (4,12)] 1 3 node2906 node2907
private theorem node2909 : Cert [(0,9), (0,9), (0,9), (8,9)] 10 :=
  ask [(0,9), (0,9), (0,9), (8,9)] 0 1 (move 2 node944) node884
private theorem node2910 : Cert [(0,2), (0,2), (2,2), (2,11), (2,11), (2,11), (10,11)] 13 :=
  combine node599 (move 2 node2909)
private theorem node2911 : Cert [(0,2), (0,2), (3,5), (4,5)] 6 :=
  combine node31 (move 3 node21)
private theorem node2912 : Cert [(0,5), (0,5), (3,5), (4,5)] 7 :=
  ask [(0,5), (0,5), (3,5), (4,5)] 1 2 node802 node2911
private theorem node2913 : Cert [(0,0), (0,6), (4,6), (5,6)] 6 :=
  combine (point 1) node990
private theorem node2914 : Cert [(0,1), (0,7), (5,7), (6,7)] 7 :=
  ask [(0,1), (0,7), (5,7), (6,7)] 0 0 (move 1 node2913) node2795
private theorem node2915 : Cert [(0,7), (0,7), (5,7), (6,7)] 8 :=
  ask [(0,7), (0,7), (5,7), (6,7)] 0 1 (move 2 node2912) node2914
private theorem node2916 : Cert [(0,1), (0,1), (0,1), (4,11), (4,11), (9,11), (10,11)] 10 :=
  combine node11 (move 4 node2915)
private theorem node2917 : Cert [(0,5), (3,5), (4,5)] 6 :=
  ask [(0,5), (3,5), (4,5)] 0 1 (move 2 node648) node1743
private theorem node2918 : Cert [(0,1), (0,1), (0,1), (0,3), (6,11), (9,11), (10,11)] 10 :=
  combine node560 (move 6 node2917)
private theorem node2919 : Cert [(0,1), (0,1), (0,1), (2,3), (2,5)] 5 :=
  combine node11 (move 2 node557)
private theorem node2920 : Cert [(0,1), (0,1), (0,1), (0,3), (0,5)] 7 :=
  ask [(0,1), (0,1), (0,1), (0,3), (0,5)] 3 1 node2919 node2029
private theorem node2921 : Cert [(0,1), (0,1), (0,1), (0,3), (0,5), (9,11), (10,11)] 10 :=
  combine node2920 (move 9 node21)
private theorem node2922 : Cert [(0,1), (0,1), (0,1), (0,3), (0,11), (9,11), (10,11)] 11 :=
  ask [(0,1), (0,1), (0,1), (0,3), (0,11), (9,11), (10,11)] 4 5 node2918 node2921
private theorem node2923 : Cert [(0,1), (0,1), (0,1), (0,11), (0,11), (9,11), (10,11)] 12 :=
  ask [(0,1), (0,1), (0,1), (0,11), (0,11), (9,11), (10,11)] 3 3 node2916 node2922
private theorem node2924 : Cert [(0,1), (0,1), (0,1), (0,8), (0,8), (0,8), (10,11)] 11 :=
  combine node2811 (move 10 node4)
private theorem node2925 : Cert [(0,1), (0,1), (0,1), (0,11), (0,11), (0,11), (10,11)] 13 :=
  ask [(0,1), (0,1), (0,1), (0,11), (0,11), (0,11), (10,11)] 5 8 node2923 node2924
private theorem node2926 : Cert [(0,2), (0,2), (0,2), (0,11), (0,11), (0,11), (10,11)] 14 :=
  ask [(0,2), (0,2), (0,2), (0,11), (0,11), (0,11), (10,11)] 2 1 node2910 node2925
private theorem node2927 : Cert [(0,3), (0,3), (6,12), (7,12), (11,12), (11,12)] 11 :=
  combine node79 (move 6 node2013)
private theorem node2928 : Cert [(0,3), (0,3), (0,5), (7,12), (11,12), (11,12)] 11 :=
  combine node427 (move 7 node131)
private theorem node2929 : Cert [(0,3), (0,3), (0,12), (7,12), (11,12), (11,12)] 12 :=
  ask [(0,3), (0,3), (0,12), (7,12), (11,12), (11,12)] 2 5 node2927 node2928
private theorem node2930 : Cert [(0,3), (0,3), (0,10), (7,10), (7,10), (11,12)] 12 :=
  combine node836 (move 11 node4)
private theorem node2931 : Cert [(0,3), (0,3), (0,12), (7,12), (7,12), (11,12)] 13 :=
  ask [(0,3), (0,3), (0,12), (7,12), (7,12), (11,12)] 4 10 node2929 node2930
private theorem node2932 : Cert [(0,3), (0,3), (0,5), (5,5)] 6 :=
  combine node427 (move 5 (point 1))
private theorem node2933 : Cert [(0,3), (0,3), (0,6), (5,6)] 8 :=
  ask [(0,3), (0,3), (0,6), (5,6)] 3 5 node942 node2932
private theorem node2934 : Cert [(0,3), (0,3), (0,6), (5,6), (9,12), (11,12)] 11 :=
  combine node2933 (move 9 node46)
private theorem node2935 : Cert [(0,3), (0,3), (0,6), (6,6), (6,8)] 9 :=
  combine node941 (move 6 node30)
private theorem node2936 : Cert [(0,3), (0,3), (0,5), (5,5), (5,8)] 8 :=
  combine node427 (move 5 node78)
private theorem node2937 : Cert [(0,3), (0,3), (0,6), (5,6), (5,8)] 10 :=
  ask [(0,3), (0,3), (0,6), (5,6), (5,8)] 3 5 node2935 node2936
private theorem node2938 : Cert [(0,3), (0,3), (0,6), (5,6), (5,8), (11,12)] 11 :=
  combine node2937 (move 11 node4)
private theorem node2939 : Cert [(0,3), (0,3), (0,6), (5,6), (5,12), (11,12)] 12 :=
  ask [(0,3), (0,3), (0,6), (5,6), (5,12), (11,12)] 4 8 node2934 node2938
private theorem node2940 : Cert [(0,1), (1,1), (1,2), (1,2)] 3 :=
  combine node4 (move 1 node25)
private theorem node2941 : Cert [(0,1), (0,1), (0,2), (0,2)] 4 :=
  ask [(0,1), (0,1), (0,2), (0,2)] 1 0 node2940 node1449
private theorem node2942 : Cert [(0,0), (0,2), (0,3), (0,3)] 5 :=
  combine (point 1) node2436
private theorem node2943 : Cert [(0,2), (0,2), (0,3), (0,3)] 6 :=
  ask [(0,2), (0,2), (0,3), (0,3)] 0 0 (move 1 node2941) node2942
private theorem node2944 : Cert [(0,0), (0,3), (0,4), (0,4)] 6 :=
  combine (point 1) node2437
private theorem node2945 : Cert [(0,3), (0,3), (0,4), (0,4)] 7 :=
  ask [(0,3), (0,3), (0,4), (0,4)] 0 0 (move 1 node2943) node2944
private theorem node2946 : Cert [(0,3), (0,3), (0,4), (0,4), (8,12), (11,12)] 11 :=
  combine node2945 (move 8 node107)
private theorem node2947 : Cert [(0,2), (0,3), (0,3), (0,6)] 8 :=
  ask [(0,2), (0,3), (0,3), (0,6)] 0 0 (move 1 node867) node2115
private theorem node2948 : Cert [(0,3), (0,4), (0,4), (0,7)] 9 :=
  ask [(0,3), (0,4), (0,4), (0,7)] 0 0 (move 1 node2947) node2268
private theorem node2949 : Cert [(0,0), (0,3), (0,4), (0,4), (0,7)] 9 :=
  combine (point 1) node2948
private theorem node2950 : Cert [(0,3), (0,3), (0,4), (0,4), (0,7)] 10 :=
  ask [(0,3), (0,3), (0,4), (0,4), (0,7)] 0 0 (move 1 node2210) node2949
private theorem node2951 : Cert [(0,3), (0,3), (0,4), (0,4), (0,7), (11,12)] 11 :=
  combine node2950 (move 11 node4)
private theorem node2952 : Cert [(0,3), (0,3), (0,4), (0,4), (0,12), (11,12)] 12 :=
  ask [(0,3), (0,3), (0,4), (0,4), (0,12), (11,12)] 4 7 node2946 node2951
private theorem node2953 : Cert [(0,3), (0,3), (0,6), (0,6), (0,12), (11,12)] 13 :=
  ask [(0,3), (0,3), (0,6), (0,6), (0,12), (11,12)] 3 4 node2939 node2952
private theorem node2954 : Cert [(0,3), (0,3), (0,12), (0,12), (0,12), (11,12)] 14 :=
  ask [(0,3), (0,3), (0,12), (0,12), (0,12), (11,12)] 3 6 node2931 node2953
private theorem node2955 : Cert [(0,0), (0,3), (0,3), (0,12), (0,12), (0,12), (11,12)] 14 :=
  combine (point 1) node2954
private theorem node2956 : Cert [(0,3), (0,3), (0,3), (0,12), (0,12), (0,12), (11,12)] 15 :=
  ask [(0,3), (0,3), (0,3), (0,12), (0,12), (0,12), (11,12)] 0 0 (move 1 node2926) node2955
private theorem node2957 : Cert [(0,3), (0,3), (0,3), (4,10), (4,10), (4,10), (4,10)] 14 :=
  combine node81 (move 4 node498)
private theorem node2958 : Cert [(0,3), (0,3), (0,3), (0,3), (6,10), (8,10), (9,10)] 11 :=
  combine node83 (move 6 node673)
private theorem node2959 : Cert [(0,3), (0,3), (0,3), (0,3), (0,5), (8,10), (9,10)] 11 :=
  combine node2252 (move 8 node21)
private theorem node2960 : Cert [(0,3), (0,3), (0,3), (0,3), (0,10), (8,10), (9,10)] 12 :=
  ask [(0,3), (0,3), (0,3), (0,3), (0,10), (8,10), (9,10)] 4 5 node2958 node2959
private theorem node2961 : Cert [(0,3), (0,3), (0,3), (0,3), (4,7), (4,7)] 10 :=
  combine node83 (move 4 node79)
private theorem node2962 : Cert [(0,1), (0,1), (0,1), (0,3), (0,3), (5,7)] 8 :=
  combine node1456 (move 5 node29)
private theorem node2963 : Cert [(0,1), (1,1), (1,1), (1,3), (1,3), (1,4)] 6 :=
  combine node4 (move 1 node1093)
private theorem node2964 : Cert [(0,0), (0,1), (0,3), (0,3), (0,4)] 7 :=
  combine (point 1) node893
private theorem node2965 : Cert [(0,0), (0,0), (0,1), (0,3), (0,3), (0,4)] 7 :=
  combine (point 1) node2964
private theorem node2966 : Cert [(0,1), (0,1), (0,1), (0,3), (0,3), (0,4)] 8 :=
  ask [(0,1), (0,1), (0,1), (0,3), (0,3), (0,4)] 1 0 node2963 node2965
private theorem node2967 : Cert [(0,1), (0,1), (0,1), (0,3), (0,3), (0,7)] 9 :=
  ask [(0,1), (0,1), (0,1), (0,3), (0,3), (0,7)] 5 4 node2962 node2966
private theorem node2968 : Cert [(0,3), (0,3), (0,3), (0,3), (0,3), (0,7)] 10 :=
  ask [(0,3), (0,3), (0,3), (0,3), (0,3), (0,7)] 2 1 node2070 node2967
private theorem node2969 : Cert [(0,3), (0,3), (0,3), (0,3), (0,7), (0,7)] 11 :=
  ask [(0,3), (0,3), (0,3), (0,3), (0,7), (0,7)] 4 3 node2961 node2968
private theorem node2970 : Cert [(0,3), (0,3), (0,3), (0,3), (0,7), (0,7), (9,10)] 12 :=
  combine node2969 (move 9 node4)
private theorem node2971 : Cert [(0,3), (0,3), (0,3), (0,3), (0,10), (0,10), (9,10)] 13 :=
  ask [(0,3), (0,3), (0,3), (0,3), (0,10), (0,10), (9,10)] 5 7 node2960 node2970
private theorem node2972 : Cert [(0,3), (0,3), (0,3), (0,3), (4,8), (4,8), (4,8)] 12 :=
  combine node83 (move 4 node233)
private theorem node2973 : Cert [(0,2), (0,2), (1,2), (1,2), (1,2), (5,7)] 7 :=
  combine node461 (move 5 node29)
private theorem node2974 : Cert [(0,2), (0,2), (1,2), (1,2), (1,2), (1,7)] 8 :=
  ask [(0,2), (0,2), (1,2), (1,2), (1,2), (1,7)] 5 4 node2973 node2466
private theorem node2975 : Cert [(0,2), (0,2), (1,2), (1,2), (1,2), (1,7), (7,7)] 8 :=
  combine node2974 (move 7 (point 1))
private theorem node2976 : Cert [(0,2), (0,2), (1,2), (1,2), (1,2), (1,6), (6,6)] 8 :=
  combine node2065 (move 6 (point 1))
private theorem node2977 : Cert [(0,2), (0,2), (1,2), (1,2), (1,2), (1,7), (6,7)] 9 :=
  ask [(0,2), (0,2), (1,2), (1,2), (1,2), (1,7), (6,7)] 6 6 node2975 node2976
private theorem node2978 : Cert [(0,3), (2,3), (3,3), (3,3), (3,8), (7,8)] 7 :=
  combine node48 (move 3 node138)
private theorem node2979 : Cert [(0,2), (2,2), (2,2), (2,3), (2,8), (7,8)] 7 :=
  combine node49 (move 2 node490)
private theorem node2980 : Cert [(0,3), (2,3), (2,3), (2,3), (2,8), (7,8)] 8 :=
  ask [(0,3), (2,3), (2,3), (2,3), (2,8), (7,8)] 2 2 node2978 node2979
private theorem node2981 : Cert [(0,0), (0,3), (2,3), (2,3), (2,3), (2,8), (7,8)] 8 :=
  combine (point 1) node2980
private theorem node2982 : Cert [(0,3), (0,3), (2,3), (2,3), (2,3), (2,8), (7,8)] 10 :=
  ask [(0,3), (0,3), (2,3), (2,3), (2,3), (2,8), (7,8)] 0 0 (move 1 node2977) node2981
private theorem node2983 : Cert [(0,1), (0,1), (0,1), (0,3), (0,3), (0,8), (8,8)] 9 :=
  combine node2473 (move 8 (point 1))
private theorem node2984 : Cert [(0,1), (0,1), (0,1), (0,3), (0,3), (0,7), (7,7)] 9 :=
  combine node2967 (move 7 (point 1))
private theorem node2985 : Cert [(0,1), (0,1), (0,1), (0,3), (0,3), (0,8), (7,8)] 10 :=
  ask [(0,1), (0,1), (0,1), (0,3), (0,3), (0,8), (7,8)] 6 7 node2983 node2984
private theorem node2986 : Cert [(0,3), (0,3), (0,3), (0,3), (0,3), (0,8), (7,8)] 11 :=
  ask [(0,3), (0,3), (0,3), (0,3), (0,3), (0,8), (7,8)] 2 1 node2982 node2985
private theorem node2987 : Cert [(0,3), (0,3), (0,3), (0,3), (3,3), (3,6), (3,6)] 10 :=
  combine node83 (move 3 node80)
private theorem node2988 : Cert [(0,1), (0,1), (1,1), (1,1), (1,5), (1,5)] 7 :=
  combine node6 (move 1 node1352)
private theorem node2989 : Cert [(0,0), (0,0), (0,0), (0,1), (0,5), (0,5)] 6 :=
  combine (point 1) node1359
private theorem node2990 : Cert [(0,1), (0,1), (0,1), (0,1), (0,5), (0,5)] 8 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,5), (0,5)] 2 0 node2988 node2989
private theorem node2991 : Cert [(0,0), (1,2), (1,2), (1,2), (1,2), (1,6), (1,6)] 8 :=
  combine (point 1) (move 1 node2990)
private theorem node2992 : Cert [(0,2), (1,2), (1,2), (1,2), (1,2), (1,6), (1,6)] 9 :=
  ask [(0,2), (1,2), (1,2), (1,2), (1,2), (1,6), (1,6)] 0 0 (move 1 node2486) node2991
private theorem node2993 : Cert [(0,2), (0,2), (2,2), (2,6), (2,6)] 8 :=
  combine node31 (move 2 node232)
private theorem node2994 : Cert [(0,0), (0,0), (0,5), (4,5)] 4 :=
  combine (point 1) node488
private theorem node2995 : Cert [(0,1), (1,1), (1,1), (1,6), (5,6)] 5 :=
  combine node4 (move 1 node2994)
private theorem node2996 : Cert [(0,0), (0,1), (0,6), (5,6)] 5 :=
  combine (point 1) node490
private theorem node2997 : Cert [(0,0), (0,0), (0,1), (0,6), (5,6)] 5 :=
  combine (point 1) node2996
private theorem node2998 : Cert [(0,1), (0,1), (0,1), (0,6), (5,6)] 6 :=
  ask [(0,1), (0,1), (0,1), (0,6), (5,6)] 1 0 node2995 node2997
private theorem node2999 : Cert [(0,1), (0,1), (0,1), (0,6), (0,6)] 7 :=
  ask [(0,1), (0,1), (0,1), (0,6), (0,6)] 4 4 node2998 node2318
private theorem node3000 : Cert [(0,2), (0,2), (0,2), (0,6), (0,6)] 9 :=
  ask [(0,2), (0,2), (0,2), (0,6), (0,6)] 2 1 node2993 node2999
private theorem node3001 : Cert [(0,0), (0,2), (0,2), (0,2), (0,6), (0,6)] 9 :=
  combine (point 1) node3000
private theorem node3002 : Cert [(0,0), (0,0), (0,2), (0,2), (0,2), (0,6), (0,6)] 9 :=
  combine (point 1) node3001
private theorem node3003 : Cert [(0,2), (0,2), (0,2), (0,2), (0,2), (0,6), (0,6)] 10 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,2), (0,6), (0,6)] 1 0 node2992 node3002
private theorem node3004 : Cert [(0,3), (0,3), (0,3), (0,3), (0,3), (0,6), (0,6)] 11 :=
  ask [(0,3), (0,3), (0,3), (0,3), (0,3), (0,6), (0,6)] 4 2 node2987 node3003
private theorem node3005 : Cert [(0,3), (0,3), (0,3), (0,3), (0,3), (0,8), (0,8)] 12 :=
  ask [(0,3), (0,3), (0,3), (0,3), (0,3), (0,8), (0,8)] 6 6 node2986 node3004
private theorem node3006 : Cert [(0,3), (0,3), (0,3), (0,3), (0,8), (0,8), (0,8)] 13 :=
  ask [(0,3), (0,3), (0,3), (0,3), (0,8), (0,8), (0,8)] 4 3 node2972 node3005
private theorem node3007 : Cert [(0,3), (0,3), (0,3), (0,3), (0,10), (0,10), (0,10)] 14 :=
  ask [(0,3), (0,3), (0,3), (0,3), (0,10), (0,10), (0,10)] 6 8 node2971 node3006
private theorem node3008 : Cert [(0,3), (0,3), (0,3), (0,10), (0,10), (0,10), (0,10)] 15 :=
  ask [(0,3), (0,3), (0,3), (0,10), (0,10), (0,10), (0,10)] 3 3 node2957 node3007
private theorem node3009 : Cert [(0,3), (0,3), (0,3), (0,12), (0,12), (0,12), (0,12)] 16 :=
  ask [(0,3), (0,3), (0,3), (0,12), (0,12), (0,12), (0,12)] 6 10 node2956 node3008
private theorem node3010 : Cert [(0,6), (0,6), (0,6), (0,12), (0,12), (0,12), (0,12)] 17 :=
  ask [(0,6), (0,6), (0,6), (0,12), (0,12), (0,12), (0,12)] 2 3 node2908 node3009
private theorem node3011 : Cert [(0,0), (0,6), (0,6), (0,6), (0,12), (0,12), (0,12), (0,12)] 17 :=
  combine (point 1) node3010
private theorem node3012 : Cert [(0,6), (0,6), (0,6), (0,6), (0,12), (0,12), (0,12), (0,12)] 18 :=
  ask [(0,6), (0,6), (0,6), (0,6), (0,12), (0,12), (0,12), (0,12)] 0 0 (move 1 node2893) node3011
private theorem node3013 : Cert [(0,0), (0,6), (0,6), (0,6), (0,6), (0,12), (0,12), (0,12), (0,12)] 18 :=
  combine (point 1) node3012
private theorem node3014 : Cert [(0,6), (0,6), (0,6), (0,6), (0,6), (0,12), (0,12), (0,12), (0,12)] 19 :=
  ask [(0,6), (0,6), (0,6), (0,6), (0,6), (0,12), (0,12), (0,12), (0,12)] 0 0 (move 1 node2895) node3013
private theorem node3015 : Cert [(0,7), (5,7), (5,7), (7,7), (7,13), (7,13), (11,13), (11,13)] 14 :=
  combine node616 (move 7 node475)
private theorem node3016 : Cert [(0,6), (5,6), (5,6), (5,6), (8,13), (8,13), (11,13), (11,13)] 12 :=
  combine node394 (move 8 node147)
private theorem node3017 : Cert [(0,3), (2,3), (3,3), (3,3), (3,4), (3,10), (8,10)] 9 :=
  combine node48 (move 3 node223)
private theorem node3018 : Cert [(0,1), (0,2), (5,8), (6,8)] 7 :=
  combine node66 (move 5 node125)
private theorem node3019 : Cert [(0,1), (0,2), (0,4), (6,8)] 7 :=
  combine node271 (move 6 node29)
private theorem node3020 : Cert [(0,1), (0,2), (0,8), (6,8)] 8 :=
  ask [(0,1), (0,2), (0,8), (6,8)] 2 4 node3018 node3019
private theorem node3021 : Cert [(0,2), (2,2), (2,2), (2,3), (2,4), (2,10), (8,10)] 10 :=
  combine node49 (move 2 node3020)
private theorem node3022 : Cert [(0,3), (2,3), (2,3), (2,3), (2,4), (2,10), (8,10)] 11 :=
  ask [(0,3), (2,3), (2,3), (2,3), (2,4), (2,10), (8,10)] 2 2 node3017 node3021
private theorem node3023 : Cert [(0,3), (2,3), (2,3), (2,3), (2,4), (2,10), (8,10), (10,10)] 11 :=
  combine node3022 (move 10 (point 1))
private theorem node3024 : Cert [(0,3), (2,3), (3,3), (3,3), (3,4), (3,9), (8,9), (8,9)] 9 :=
  combine node48 (move 3 node229)
private theorem node3025 : Cert [(0,1), (0,2), (4,7), (6,7), (6,7)] 7 :=
  combine node66 (move 4 node173)
private theorem node3026 : Cert [(0,1), (0,2), (0,3), (6,7), (6,7)] 7 :=
  combine node857 (move 6 node6)
private theorem node3027 : Cert [(0,1), (0,2), (0,7), (6,7), (6,7)] 8 :=
  ask [(0,1), (0,2), (0,7), (6,7), (6,7)] 2 3 node3025 node3026
private theorem node3028 : Cert [(0,2), (2,2), (2,2), (2,3), (2,4), (2,9), (8,9), (8,9)] 10 :=
  combine node49 (move 2 node3027)
private theorem node3029 : Cert [(0,3), (2,3), (2,3), (2,3), (2,4), (2,9), (8,9), (8,9)] 11 :=
  ask [(0,3), (2,3), (2,3), (2,3), (2,4), (2,9), (8,9), (8,9)] 2 2 node3024 node3028
private theorem node3030 : Cert [(0,3), (2,3), (2,3), (2,3), (2,4), (2,10), (8,10), (8,10)] 12 :=
  ask [(0,3), (2,3), (2,3), (2,3), (2,4), (2,10), (8,10), (8,10)] 7 9 node3023 node3029
private theorem node3031 : Cert [(0,1), (0,1), (0,1), (0,2), (5,8), (6,8)] 8 :=
  combine node2200 (move 5 node125)
private theorem node3032 : Cert [(0,1), (0,1), (0,1), (0,2), (0,4), (6,8)] 8 :=
  combine node2364 (move 6 node29)
private theorem node3033 : Cert [(0,1), (0,1), (0,1), (0,2), (0,8), (6,8)] 9 :=
  ask [(0,1), (0,1), (0,1), (0,2), (0,8), (6,8)] 4 4 node3031 node3032
private theorem node3034 : Cert [(0,1), (0,1), (0,1), (0,2), (0,8), (6,8), (8,8)] 9 :=
  combine node3033 (move 8 (point 1))
private theorem node3035 : Cert [(0,1), (0,1), (0,1), (0,2), (4,7), (6,7), (6,7)] 8 :=
  combine node2200 (move 4 node173)
private theorem node3036 : Cert [(0,0), (0,1), (0,2), (0,3)] 5 :=
  combine (point 1) node857
private theorem node3037 : Cert [(0,0), (0,0), (0,1), (0,2), (0,3)] 5 :=
  combine (point 1) node3036
private theorem node3038 : Cert [(0,1), (0,1), (0,1), (0,2), (0,3)] 6 :=
  ask [(0,1), (0,1), (0,1), (0,2), (0,3)] 1 0 node334 node3037
private theorem node3039 : Cert [(0,1), (0,1), (0,1), (0,2), (0,3), (6,7), (6,7)] 8 :=
  combine node3038 (move 6 node6)
private theorem node3040 : Cert [(0,1), (0,1), (0,1), (0,2), (0,7), (6,7), (6,7)] 9 :=
  ask [(0,1), (0,1), (0,1), (0,2), (0,7), (6,7), (6,7)] 4 3 node3035 node3039
private theorem node3041 : Cert [(0,1), (0,1), (0,1), (0,2), (0,8), (6,8), (6,8)] 10 :=
  ask [(0,1), (0,1), (0,1), (0,2), (0,8), (6,8), (6,8)] 6 7 node3034 node3040
private theorem node3042 : Cert [(0,2), (5,6), (5,6), (5,6), (5,7), (5,13), (11,13), (11,13)] 12 :=
  combine node29 (move 5 node3041)
private theorem node3043 : Cert [(0,6), (5,6), (5,6), (5,6), (5,7), (5,13), (11,13), (11,13)] 13 :=
  ask [(0,6), (5,6), (5,6), (5,6), (5,7), (5,13), (11,13), (11,13)] 0 2 (move 3 node3030) node3042
private theorem node3044 : Cert [(0,6), (5,6), (5,6), (5,6), (5,13), (5,13), (11,13), (11,13)] 14 :=
  ask [(0,6), (5,6), (5,6), (5,6), (5,13), (5,13), (11,13), (11,13)] 4 7 node3016 node3043
private theorem node3045 : Cert [(0,7), (5,7), (5,7), (5,7), (5,13), (5,13), (11,13), (11,13)] 15 :=
  ask [(0,7), (5,7), (5,7), (5,7), (5,13), (5,13), (11,13), (11,13)] 3 6 node3015 node3044
private theorem node3046 : Cert [(0,0), (0,3), (0,3), (0,3), (0,6)] 8 :=
  combine (point 1) node2266
private theorem node3047 : Cert [(0,4), (2,4), (2,4), (4,4), (4,7), (4,7), (4,7), (4,10)] 13 :=
  combine node174 (move 4 node3046)
private theorem node3048 : Cert [(0,3), (2,3), (2,3), (2,3), (4,7), (4,7), (4,7), (4,10)] 12 :=
  combine node51 (move 4 node2266)
private theorem node3049 : Cert [(0,3), (2,3), (3,3), (3,3), (3,3), (3,7)] 6 :=
  combine node46 (move 3 node2021)
private theorem node3050 : Cert [(0,2), (2,2), (2,2), (2,3), (2,3), (2,7)] 7 :=
  combine node29 (move 2 node2024)
private theorem node3051 : Cert [(0,3), (2,3), (2,3), (2,3), (2,3), (2,7)] 8 :=
  ask [(0,3), (2,3), (2,3), (2,3), (2,3), (2,7)] 2 2 node3049 node3050
private theorem node3052 : Cert [(0,3), (2,3), (2,3), (2,3), (2,3), (2,7), (7,7), (7,10)] 10 :=
  combine node3051 (move 7 node78)
private theorem node3053 : Cert [(0,3), (2,3), (2,3), (2,3), (2,3), (5,6)] 6 :=
  combine node370 (move 5 node4)
private theorem node3054 : Cert [(0,3), (2,3), (2,3), (2,3), (2,3), (2,6)] 7 :=
  ask [(0,3), (2,3), (2,3), (2,3), (2,3), (2,6)] 5 4 node3053 node1122
private theorem node3055 : Cert [(0,3), (2,3), (2,3), (2,3), (2,3), (2,6), (6,6), (6,10)] 10 :=
  combine node3054 (move 6 node154)
private theorem node3056 : Cert [(0,3), (2,3), (2,3), (2,3), (2,3), (2,7), (6,7), (6,10)] 11 :=
  ask [(0,3), (2,3), (2,3), (2,3), (2,3), (2,7), (6,7), (6,10)] 6 6 node3052 node3055
private theorem node3057 : Cert [(0,3), (2,3), (2,3), (3,3), (3,3), (3,5), (3,5), (3,10)] 10 :=
  combine node173 (move 3 node2142)
private theorem node3058 : Cert [(0,2), (2,2), (2,2), (2,2), (2,3), (2,5), (2,5), (2,10)] 10 :=
  combine node29 (move 2 node2146)
private theorem node3059 : Cert [(0,3), (2,3), (2,3), (2,3), (2,3), (2,5), (2,5), (2,10)] 11 :=
  ask [(0,3), (2,3), (2,3), (2,3), (2,3), (2,5), (2,5), (2,10)] 3 2 node3057 node3058
private theorem node3060 : Cert [(0,3), (2,3), (2,3), (2,3), (2,3), (2,7), (2,7), (2,10)] 12 :=
  ask [(0,3), (2,3), (2,3), (2,3), (2,3), (2,7), (2,7), (2,10)] 6 5 node3056 node3059
private theorem node3061 : Cert [(0,3), (2,3), (2,3), (2,3), (2,7), (2,7), (2,7), (2,10)] 13 :=
  ask [(0,3), (2,3), (2,3), (2,3), (2,7), (2,7), (2,7), (2,10)] 4 3 node3048 node3060
private theorem node3062 : Cert [(0,4), (2,4), (2,4), (2,4), (2,7), (2,7), (2,7), (2,10)] 14 :=
  ask [(0,4), (2,4), (2,4), (2,4), (2,7), (2,7), (2,7), (2,10)] 3 3 node3047 node3061
private theorem node3063 : Cert [(0,2), (0,2), (2,2), (2,5), (2,5), (2,5), (2,8)] 11 :=
  combine node31 (move 2 node3046)
private theorem node3064 : Cert [(0,0), (0,0), (0,4), (2,4)] 4 :=
  combine (point 1) node1711
private theorem node3065 : Cert [(0,1), (1,1), (1,1), (1,5), (3,5)] 5 :=
  combine node4 (move 1 node3064)
private theorem node3066 : Cert [(0,1), (0,5), (3,5)] 6 :=
  ask [(0,1), (0,5), (3,5)] 0 0 (move 1 node1711) node1321
private theorem node3067 : Cert [(0,0), (0,1), (0,5), (3,5)] 6 :=
  combine (point 1) node3066
private theorem node3068 : Cert [(0,0), (0,0), (0,1), (0,5), (3,5)] 6 :=
  combine (point 1) node3067
private theorem node3069 : Cert [(0,1), (0,1), (0,1), (0,5), (3,5)] 7 :=
  ask [(0,1), (0,1), (0,1), (0,5), (3,5)] 1 0 node3065 node3068
private theorem node3070 : Cert [(0,1), (0,1), (0,1), (0,5), (3,5), (5,5), (5,8)] 9 :=
  combine node3069 (move 5 node78)
private theorem node3071 : Cert [(0,3), (2,3), (2,3), (5,7)] 6 :=
  combine node173 (move 5 node29)
private theorem node3072 : Cert [(0,3), (2,3), (2,3), (2,7)] 7 :=
  ask [(0,3), (2,3), (2,3), (2,7)] 3 4 node3071 node1927
private theorem node3073 : Cert [(0,0), (0,3), (2,3), (2,3), (2,7)] 7 :=
  combine (point 1) node3072
private theorem node3074 : Cert [(0,0), (0,0), (0,3), (2,3), (2,3), (2,7)] 7 :=
  combine (point 1) node3073
private theorem node3075 : Cert [(0,1), (1,1), (1,1), (1,4), (3,4), (3,4), (3,8)] 8 :=
  combine node4 (move 1 node3074)
private theorem node3076 : Cert [(0,0), (0,4), (3,4), (3,4), (3,8)] 7 :=
  combine (point 1) node2862
private theorem node3077 : Cert [(0,1), (0,4), (3,4), (3,4), (3,8)] 8 :=
  ask [(0,1), (0,4), (3,4), (3,4), (3,8)] 0 0 (move 1 node3073) node3076
private theorem node3078 : Cert [(0,0), (0,1), (0,4), (3,4), (3,4), (3,8)] 8 :=
  combine (point 1) node3077
private theorem node3079 : Cert [(0,0), (0,0), (0,1), (0,4), (3,4), (3,4), (3,8)] 8 :=
  combine (point 1) node3078
private theorem node3080 : Cert [(0,1), (0,1), (0,1), (0,4), (3,4), (3,4), (3,8)] 9 :=
  ask [(0,1), (0,1), (0,1), (0,4), (3,4), (3,4), (3,8)] 1 0 node3075 node3079
private theorem node3081 : Cert [(0,1), (0,1), (0,1), (0,5), (3,5), (3,5), (3,8)] 10 :=
  ask [(0,1), (0,1), (0,1), (0,5), (3,5), (3,5), (3,8)] 5 4 node3070 node3080
private theorem node3082 : Cert [(0,1), (0,1), (0,1), (0,2), (2,2), (2,5), (2,8)] 9 :=
  combine node2200 (move 2 node940)
private theorem node3083 : Cert [(0,1), (0,1), (0,1), (0,1), (0,1), (0,5), (6,8)] 8 :=
  combine node2026 (move 6 node29)
private theorem node3084 : Cert [(0,1), (0,1), (0,1), (0,1), (0,1), (0,5), (0,8)] 9 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,1), (0,5), (0,8)] 6 5 node3083 node2486
private theorem node3085 : Cert [(0,1), (0,1), (0,1), (0,2), (0,2), (0,5), (0,8)] 10 :=
  ask [(0,1), (0,1), (0,1), (0,2), (0,2), (0,5), (0,8)] 4 1 node3082 node3084
private theorem node3086 : Cert [(0,1), (0,1), (0,1), (0,5), (0,5), (0,5), (0,8)] 11 :=
  ask [(0,1), (0,1), (0,1), (0,5), (0,5), (0,5), (0,8)] 4 2 node3081 node3085
private theorem node3087 : Cert [(0,2), (0,2), (0,2), (0,5), (0,5), (0,5), (0,8)] 12 :=
  ask [(0,2), (0,2), (0,2), (0,5), (0,5), (0,5), (0,8)] 2 1 node3063 node3086
private theorem node3088 : Cert [(0,2), (5,7), (5,7), (5,7), (5,10), (5,10), (5,10), (5,13)] 14 :=
  combine node29 (move 5 node3087)
private theorem node3089 : Cert [(0,7), (5,7), (5,7), (5,7), (5,10), (5,10), (5,10), (5,13)] 15 :=
  ask [(0,7), (5,7), (5,7), (5,7), (5,10), (5,10), (5,10), (5,13)] 0 2 (move 3 node3062) node3088
private theorem node3090 : Cert [(0,7), (5,7), (5,7), (5,7), (5,13), (5,13), (5,13), (5,13)] 16 :=
  ask [(0,7), (5,7), (5,7), (5,7), (5,13), (5,13), (5,13), (5,13)] 6 10 node3045 node3089
private theorem node3091 : Cert [(0,3), (0,3), (0,9), (0,9), (0,9), (0,9)] 13 :=
  ask [(0,3), (0,3), (0,9), (0,9), (0,9), (0,9)] 0 0 (move 1 node2813) node2832
private theorem node3092 : Cert [(0,0), (0,3), (0,3), (0,9), (0,9), (0,9), (0,9)] 13 :=
  combine (point 1) node3091
private theorem node3093 : Cert [(0,4), (4,4), (4,7), (4,7), (4,13), (4,13), (4,13), (4,13)] 16 :=
  combine node105 (move 4 node3092)
private theorem node3094 : Cert [(0,7), (4,7), (4,7), (4,7), (4,13), (4,13), (4,13), (4,13)] 17 :=
  ask [(0,7), (4,7), (4,7), (4,7), (4,13), (4,13), (4,13), (4,13)] 1 4 node3090 node3093
private theorem node3095 : Cert [(0,3), (0,3), (4,7), (4,7), (4,13), (4,13), (4,13), (4,13)] 17 :=
  combine node79 (move 4 node3091)
private theorem node3096 : Cert [(0,7), (0,7), (4,7), (4,7), (4,13), (4,13), (4,13), (4,13)] 18 :=
  ask [(0,7), (0,7), (4,7), (4,7), (4,13), (4,13), (4,13), (4,13)] 1 3 node3094 node3095
private theorem node3097 : Cert [(0,0), (0,3), (0,3), (0,7)] 7 :=
  combine (point 1) node934
private theorem node3098 : Cert [(0,3), (0,3), (0,3), (0,7)] 8 :=
  ask [(0,3), (0,3), (0,3), (0,7)] 0 0 (move 1 node694) node3097
private theorem node3099 : Cert [(0,3), (0,3), (0,3), (0,7), (7,13), (7,13), (10,13), (10,13)] 16 :=
  combine node3098 (move 7 node148)
private theorem node3100 : Cert [(0,3), (0,3), (0,3), (0,6), (0,6)] 9 :=
  ask [(0,3), (0,3), (0,3), (0,6), (0,6)] 0 0 (move 1 node2490) node2165
private theorem node3101 : Cert [(0,3), (0,3), (0,3), (0,6), (0,6), (8,13), (10,13), (10,13)] 15 :=
  combine node3100 (move 8 node103)
private theorem node3102 : Cert [(0,0), (0,3), (2,3), (2,4)] 5 :=
  combine (point 1) node1824
private theorem node3103 : Cert [(0,2), (0,2), (2,2), (2,5), (4,5), (4,6)] 8 :=
  combine node31 (move 2 node3102)
private theorem node3104 : Cert [(0,1), (0,1), (0,1), (3,5), (4,5), (4,6)] 6 :=
  combine node11 (move 3 node379)
private theorem node3105 : Cert [(0,1), (0,1), (0,1), (0,2), (4,5), (4,6)] 7 :=
  combine node2200 (move 4 node66)
private theorem node3106 : Cert [(0,1), (0,1), (0,1), (0,5), (4,5), (4,6)] 8 :=
  ask [(0,1), (0,1), (0,1), (0,5), (4,5), (4,6)] 3 2 node3104 node3105
private theorem node3107 : Cert [(0,2), (0,2), (0,2), (0,5), (4,5), (4,6)] 9 :=
  ask [(0,2), (0,2), (0,2), (0,5), (4,5), (4,6)] 2 1 node3103 node3106
private theorem node3108 : Cert [(0,2), (0,2), (0,2), (0,3), (3,3), (3,6)] 7 :=
  combine node1090 (move 3 node78)
private theorem node3109 : Cert [(0,2), (0,2), (0,2), (0,3), (0,3), (0,6)] 9 :=
  ask [(0,2), (0,2), (0,2), (0,3), (0,3), (0,6)] 4 2 node3108 node2034
private theorem node3110 : Cert [(0,2), (0,2), (0,2), (0,5), (0,5), (0,6)] 10 :=
  ask [(0,2), (0,2), (0,2), (0,5), (0,5), (0,6)] 4 3 node3107 node3109
private theorem node3111 : Cert [(0,1), (0,1), (0,4), (4,4), (4,5)] 5 :=
  combine node493 (move 4 node5)
private theorem node3112 : Cert [(0,1), (0,1), (0,3), (3,3), (3,5)] 6 :=
  combine node562 (move 3 node30)
private theorem node3113 : Cert [(0,1), (0,1), (0,4), (3,4), (3,5)] 7 :=
  ask [(0,1), (0,1), (0,4), (3,4), (3,5)] 3 3 node3111 node3112
private theorem node3114 : Cert [(0,2), (3,5), (4,5), (4,6)] 6 :=
  combine node29 (move 3 node379)
private theorem node3115 : Cert [(0,2), (0,2), (4,5), (4,6)] 6 :=
  combine node31 (move 4 node66)
private theorem node3116 : Cert [(0,2), (0,5), (4,5), (4,6)] 7 :=
  ask [(0,2), (0,5), (4,5), (4,6)] 1 2 node3114 node3115
private theorem node3117 : Cert [(0,0), (0,2), (0,5), (4,5), (4,6)] 7 :=
  combine (point 1) node3116
private theorem node3118 : Cert [(0,2), (0,2), (0,5), (4,5), (4,6)] 8 :=
  ask [(0,2), (0,2), (0,5), (4,5), (4,6)] 0 0 (move 1 node3113) node3117
private theorem node3119 : Cert [(0,2), (0,2), (0,5), (0,5), (0,6)] 9 :=
  ask [(0,2), (0,2), (0,5), (0,5), (0,6)] 3 3 node3118 node2210
private theorem node3120 : Cert [(0,3), (0,6), (0,6), (6,7)] 8 :=
  combine node445 (move 6 node4)
private theorem node3121 : Cert [(0,3), (0,6), (0,6), (0,7)] 9 :=
  ask [(0,3), (0,6), (0,6), (0,7)] 3 5 node3120 node2848
private theorem node3122 : Cert [(0,0), (0,3), (0,6), (0,6), (0,7)] 9 :=
  combine (point 1) node3121
private theorem node3123 : Cert [(0,3), (0,3), (0,6), (0,6), (0,7)] 10 :=
  ask [(0,3), (0,3), (0,6), (0,6), (0,7)] 0 0 (move 1 node3119) node3122
private theorem node3124 : Cert [(0,0), (0,3), (0,3), (0,6), (0,6), (0,7)] 10 :=
  combine (point 1) node3123
private theorem node3125 : Cert [(0,3), (0,3), (0,3), (0,6), (0,6), (0,7)] 11 :=
  ask [(0,3), (0,3), (0,3), (0,6), (0,6), (0,7)] 0 0 (move 1 node3110) node3124
private theorem node3126 : Cert [(0,3), (0,3), (0,3), (0,6), (0,6), (0,7), (10,13), (10,13)] 15 :=
  combine node3125 (move 10 node79)
private theorem node3127 : Cert [(0,3), (0,3), (0,3), (0,6), (0,6), (0,13), (10,13), (10,13)] 16 :=
  ask [(0,3), (0,3), (0,3), (0,6), (0,6), (0,13), (10,13), (10,13)] 5 7 node3101 node3126
private theorem node3128 : Cert [(0,3), (0,3), (0,3), (0,7), (0,13), (0,13), (10,13), (10,13)] 17 :=
  ask [(0,3), (0,3), (0,3), (0,7), (0,13), (0,13), (10,13), (10,13)] 4 6 node3099 node3127
private theorem node3129 : Cert [(0,3), (0,5), (5,5)] 5 :=
  combine node2341 (move 5 (point 1))
private theorem node3130 : Cert [(0,3), (0,5), (5,5), (5,5)] 5 :=
  combine node3129 (move 5 (point 1))
private theorem node3131 : Cert [(0,3), (0,4), (4,4)] 4 :=
  combine node832 (move 4 (point 1))
private theorem node3132 : Cert [(0,3), (0,4), (4,4), (4,5)] 5 :=
  combine node3131 (move 4 node4)
private theorem node3133 : Cert [(0,3), (0,5), (4,5), (4,5)] 6 :=
  ask [(0,3), (0,5), (4,5), (4,5)] 2 4 node3130 node3132
private theorem node3134 : Cert [(0,3), (0,5), (4,5), (4,5), (7,9)] 8 :=
  combine node3133 (move 7 node29)
private theorem node3135 : Cert [(0,3), (0,5), (4,5), (4,5), (6,6)] 6 :=
  combine node3133 (move 6 (point 1))
private theorem node3136 : Cert [(0,3), (0,5), (4,5)] 6 :=
  ask [(0,3), (0,5), (4,5)] 2 4 node3129 node3131
private theorem node3137 : Cert [(0,3), (0,5), (4,5), (5,5)] 6 :=
  combine node3136 (move 5 (point 1))
private theorem node3138 : Cert [(0,3), (0,5), (4,5), (5,5), (5,5)] 6 :=
  combine node3137 (move 5 (point 1))
private theorem node3139 : Cert [(0,3), (0,4), (4,4), (4,4)] 4 :=
  combine node3131 (move 4 (point 1))
private theorem node3140 : Cert [(0,3), (0,4), (4,4), (4,4), (4,5)] 5 :=
  combine node3139 (move 4 node4)
private theorem node3141 : Cert [(0,3), (0,5), (4,5), (4,5), (4,5)] 7 :=
  ask [(0,3), (0,5), (4,5), (4,5), (4,5)] 3 4 node3138 node3140
private theorem node3142 : Cert [(0,3), (0,5), (4,5), (4,5), (4,6)] 8 :=
  ask [(0,3), (0,5), (4,5), (4,5), (4,6)] 4 5 node3135 node3141
private theorem node3143 : Cert [(0,3), (0,5), (4,5), (4,5), (4,9)] 9 :=
  ask [(0,3), (0,5), (4,5), (4,5), (4,9)] 4 6 node3134 node3142
private theorem node3144 : Cert [(0,3), (0,3), (0,3), (4,5), (4,9)] 9 :=
  combine node81 (move 4 node433)
private theorem node3145 : Cert [(0,3), (0,5), (0,5), (4,5), (4,9)] 10 :=
  ask [(0,3), (0,5), (0,5), (4,5), (4,9)] 2 3 node3143 node3144
private theorem node3146 : Cert [(0,2), (0,2), (0,2), (3,6), (3,8), (3,8), (7,8), (7,12)] 14 :=
  combine node33 (move 3 node3145)
private theorem node3147 : Cert [(0,2), (0,2), (0,2), (0,2), (4,8), (4,8), (7,8), (7,12)] 13 :=
  combine node77 (move 4 node2864)
private theorem node3148 : Cert [(0,2), (0,2), (0,2), (2,2), (2,3), (2,8)] 8 :=
  combine node33 (move 2 node262)
private theorem node3149 : Cert [(0,1), (0,1), (1,1), (1,1), (1,3), (1,8)] 7 :=
  combine node6 (move 1 node1216)
private theorem node3150 : Cert [(0,1), (2,3), (2,8)] 5 :=
  combine node4 (move 2 node261)
private theorem node3151 : Cert [(0,1), (0,3), (0,8)] 6 :=
  ask [(0,1), (0,3), (0,8)] 1 1 node3150 node2389
private theorem node3152 : Cert [(0,0), (0,1), (0,3), (0,8)] 6 :=
  combine (point 1) node3151
private theorem node3153 : Cert [(0,0), (0,0), (0,1), (0,3), (0,8)] 6 :=
  combine (point 1) node3152
private theorem node3154 : Cert [(0,0), (0,0), (0,0), (0,1), (0,3), (0,8)] 6 :=
  combine (point 1) node3153
private theorem node3155 : Cert [(0,1), (0,1), (0,1), (0,1), (0,3), (0,8)] 8 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,3), (0,8)] 2 0 node3149 node3154
private theorem node3156 : Cert [(0,2), (0,2), (0,2), (0,2), (0,3), (0,8)] 9 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,3), (0,8)] 3 1 node3148 node3155
private theorem node3157 : Cert [(0,2), (0,2), (0,2), (0,2), (0,3), (0,8), (8,8), (8,12)] 12 :=
  combine node3156 (move 8 node154)
private theorem node3158 : Cert [(0,2), (0,2), (0,2), (0,2), (0,3), (5,7)] 8 :=
  combine node1094 (move 5 node29)
private theorem node3159 : Cert [(0,2), (0,2), (0,2), (2,2), (2,3), (2,4)] 7 :=
  combine node33 (move 2 node67)
private theorem node3160 : Cert [(0,2), (0,2), (0,2), (0,2), (0,3), (0,4)] 8 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,3), (0,4)] 3 1 node3159 node2767
private theorem node3161 : Cert [(0,2), (0,2), (0,2), (0,2), (0,3), (0,7)] 9 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,3), (0,7)] 5 4 node3158 node3160
private theorem node3162 : Cert [(0,2), (0,2), (0,2), (0,2), (0,3), (0,7), (7,7), (7,12)] 12 :=
  combine node3161 (move 7 node258)
private theorem node3163 : Cert [(0,2), (0,2), (0,2), (0,2), (0,3), (0,8), (7,8), (7,12)] 13 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,3), (0,8), (7,8), (7,12)] 6 7 node3157 node3162
private theorem node3164 : Cert [(0,2), (0,2), (0,2), (0,2), (0,8), (0,8), (7,8), (7,12)] 14 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,8), (0,8), (7,8), (7,12)] 4 3 node3147 node3163
private theorem node3165 : Cert [(0,2), (0,2), (0,2), (0,6), (0,8), (0,8), (7,8), (7,12)] 15 :=
  ask [(0,2), (0,2), (0,2), (0,6), (0,8), (0,8), (7,8), (7,12)] 3 2 node3146 node3164
private theorem node3166 : Cert [(0,2), (0,2), (3,6), (3,8), (3,8), (7,8), (7,12)] 13 :=
  combine node31 (move 3 node3145)
private theorem node3167 : Cert [(0,1), (0,6), (6,6), (6,10)] 7 :=
  combine node261 (move 6 node154)
private theorem node3168 : Cert [(0,1), (0,5), (5,5), (5,10)] 7 :=
  combine node433 (move 5 node258)
private theorem node3169 : Cert [(0,1), (0,6), (5,6), (5,10)] 8 :=
  ask [(0,1), (0,6), (5,6), (5,10)] 2 5 node3167 node3168
private theorem node3170 : Cert [(0,6), (0,6), (5,6), (5,10)] 9 :=
  ask [(0,6), (0,6), (5,6), (5,10)] 0 1 (move 2 node2864) node3169
private theorem node3171 : Cert [(0,0), (0,6), (0,6), (5,6), (5,10)] 9 :=
  combine (point 1) node3170
private theorem node3172 : Cert [(0,2), (0,2), (2,2), (2,8), (2,8), (7,8), (7,12)] 12 :=
  combine node31 (move 2 node3171)
private theorem node3173 : Cert [(0,7), (5,7), (6,7), (9,11)] 8 :=
  combine node997 (move 9 node29)
private theorem node3174 : Cert [(0,7), (5,7), (7,7), (7,8)] 6 :=
  combine node347 (move 7 node4)
private theorem node3175 : Cert [(0,6), (5,6), (6,6), (6,8)] 6 :=
  combine node351 (move 6 node29)
private theorem node3176 : Cert [(0,7), (5,7), (6,7), (6,8)] 7 :=
  ask [(0,7), (5,7), (6,7), (6,8)] 2 6 node3174 node3175
private theorem node3177 : Cert [(0,7), (5,7), (6,7), (6,11)] 9 :=
  ask [(0,7), (5,7), (6,7), (6,11)] 3 8 node3173 node3176
private theorem node3178 : Cert [(0,0), (0,7), (5,7), (6,7), (6,11)] 9 :=
  combine (point 1) node3177
private theorem node3179 : Cert [(0,0), (0,0), (0,7), (5,7), (6,7), (6,11)] 9 :=
  combine (point 1) node3178
private theorem node3180 : Cert [(0,1), (1,1), (1,1), (1,8), (6,8), (7,8), (7,12)] 10 :=
  combine node4 (move 1 node3179)
private theorem node3181 : Cert [(0,1), (1,1), (1,6)] 4 :=
  combine node4 (move 1 node258)
private theorem node3182 : Cert [(0,2), (1,2), (1,6)] 6 :=
  ask [(0,2), (1,2), (1,6)] 1 1 node1298 node3181
private theorem node3183 : Cert [(0,0), (0,2), (1,2), (1,6)] 6 :=
  combine (point 1) node3182
private theorem node3184 : Cert [(0,2), (0,2), (1,2), (1,6)] 7 :=
  ask [(0,2), (0,2), (1,2), (1,6)] 0 0 (move 1 node436) node3183
private theorem node3185 : Cert [(0,1), (2,4), (3,4), (3,8)] 7 :=
  combine node4 (move 2 node3182)
private theorem node3186 : Cert [(0,4), (2,4), (3,4), (3,8)] 8 :=
  ask [(0,4), (2,4), (3,4), (3,8)] 0 1 (move 2 node3184) node3185
private theorem node3187 : Cert [(0,1), (4,8), (6,8), (7,8), (7,12)] 9 :=
  combine node4 (move 4 node3186)
private theorem node3188 : Cert [(0,1), (0,3), (6,8), (7,8), (7,12)] 9 :=
  combine node557 (move 6 node3182)
private theorem node3189 : Cert [(0,1), (0,8), (6,8), (7,8), (7,12)] 10 :=
  ask [(0,1), (0,8), (6,8), (7,8), (7,12)] 1 3 node3187 node3188
private theorem node3190 : Cert [(0,0), (0,1), (0,8), (6,8), (7,8), (7,12)] 10 :=
  combine (point 1) node3189
private theorem node3191 : Cert [(0,0), (0,0), (0,1), (0,8), (6,8), (7,8), (7,12)] 10 :=
  combine (point 1) node3190
private theorem node3192 : Cert [(0,1), (0,1), (0,1), (0,8), (6,8), (7,8), (7,12)] 11 :=
  ask [(0,1), (0,1), (0,1), (0,8), (6,8), (7,8), (7,12)] 1 0 node3180 node3191
private theorem node3193 : Cert [(0,1), (0,1), (0,1), (0,5), (0,5), (7,8), (7,12)] 11 :=
  combine node1360 (move 7 node433)
private theorem node3194 : Cert [(0,1), (0,1), (0,1), (0,8), (0,8), (7,8), (7,12)] 12 :=
  ask [(0,1), (0,1), (0,1), (0,8), (0,8), (7,8), (7,12)] 4 5 node3192 node3193
private theorem node3195 : Cert [(0,2), (0,2), (0,2), (0,8), (0,8), (7,8), (7,12)] 13 :=
  ask [(0,2), (0,2), (0,2), (0,8), (0,8), (7,8), (7,12)] 2 1 node3172 node3194
private theorem node3196 : Cert [(0,2), (0,2), (0,6), (0,8), (0,8), (7,8), (7,12)] 14 :=
  ask [(0,2), (0,2), (0,6), (0,8), (0,8), (7,8), (7,12)] 2 2 node3166 node3195
private theorem node3197 : Cert [(0,3), (0,7)] 5 :=
  ask [(0,3), (0,7)] 1 4 node220 node832
private theorem node3198 : Cert [(0,3), (0,7), (7,9), (8,9)] 8 :=
  combine node3197 (move 7 node21)
private theorem node3199 : Cert [(0,3), (0,6), (0,6), (8,9)] 8 :=
  combine node445 (move 8 node4)
private theorem node3200 : Cert [(0,3), (0,7), (0,9), (8,9)] 9 :=
  ask [(0,3), (0,7), (0,9), (8,9)] 2 6 node3198 node3199
private theorem node3201 : Cert [(0,3), (3,7), (3,7), (3,7)] 8 :=
  combine node43 (move 3 node233)
private theorem node3202 : Cert [(0,2), (0,2), (0,7), (0,7)] 8 :=
  ask [(0,2), (0,2), (0,7), (0,7)] 3 5 node1992 node438
private theorem node3203 : Cert [(0,3), (0,7), (0,7), (0,7)] 9 :=
  ask [(0,3), (0,7), (0,7), (0,7)] 1 2 node3201 node3202
private theorem node3204 : Cert [(0,3), (0,7), (0,9), (0,9)] 10 :=
  ask [(0,3), (0,7), (0,9), (0,9)] 3 7 node3200 node3203
private theorem node3205 : Cert [(0,3), (0,7), (0,9), (0,9), (9,9), (9,13)] 13 :=
  combine node3204 (move 9 node154)
private theorem node3206 : Cert [(0,3), (1,4), (1,4)] 6 :=
  ask [(0,3), (1,4), (1,4)] 0 0 (move 1 node2436) node448
private theorem node3207 : Cert [(0,3), (4,7), (5,8), (5,8)] 8 :=
  combine node43 (move 4 node3206)
private theorem node3208 : Cert [(0,3), (0,7), (5,8), (5,8)] 9 :=
  ask [(0,3), (0,7), (5,8), (5,8)] 1 3 node3207 node207
private theorem node3209 : Cert [(0,3), (0,4), (0,4), (6,8)] 8 :=
  combine node2437 (move 6 node29)
private theorem node3210 : Cert [(0,3), (0,4), (0,4), (0,8)] 9 :=
  ask [(0,3), (0,4), (0,4), (0,8)] 3 5 node3209 node2446
private theorem node3211 : Cert [(0,3), (0,7), (0,8), (0,8)] 10 :=
  ask [(0,3), (0,7), (0,8), (0,8)] 2 4 node3208 node3210
private theorem node3212 : Cert [(0,3), (0,7), (0,8), (0,8), (8,8), (8,13)] 13 :=
  combine node3211 (move 8 node258)
private theorem node3213 : Cert [(0,3), (0,7), (0,9), (0,9), (8,9), (8,13)] 14 :=
  ask [(0,3), (0,7), (0,9), (0,9), (8,9), (8,13)] 4 8 node3205 node3212
private theorem node3214 : Cert [(0,0), (0,3), (0,7), (0,9), (0,9), (8,9), (8,13)] 14 :=
  combine (point 1) node3213
private theorem node3215 : Cert [(0,3), (0,3), (0,7), (0,9), (0,9), (8,9), (8,13)] 15 :=
  ask [(0,3), (0,3), (0,7), (0,9), (0,9), (8,9), (8,13)] 0 0 (move 1 node3196) node3214
private theorem node3216 : Cert [(0,0), (0,3), (0,3), (0,7), (0,9), (0,9), (8,9), (8,13)] 15 :=
  combine (point 1) node3215
private theorem node3217 : Cert [(0,3), (0,3), (0,3), (0,7), (0,9), (0,9), (8,9), (8,13)] 16 :=
  ask [(0,3), (0,3), (0,3), (0,7), (0,9), (0,9), (8,9), (8,13)] 0 0 (move 1 node3165) node3216
private theorem node3218 : Cert [(0,0), (0,4), (2,4), (2,4)] 5 :=
  combine (point 1) node174
private theorem node3219 : Cert [(0,2), (0,2), (2,2), (2,6), (4,6), (4,6)] 8 :=
  combine node31 (move 2 node3218)
private theorem node3220 : Cert [(0,1), (1,1), (1,1), (1,6), (4,6), (4,6)] 7 :=
  combine node4 (move 1 node2672)
private theorem node3221 : Cert [(0,0), (0,1), (0,6), (4,6), (4,6)] 7 :=
  combine (point 1) node1326
private theorem node3222 : Cert [(0,0), (0,0), (0,1), (0,6), (4,6), (4,6)] 7 :=
  combine (point 1) node3221
private theorem node3223 : Cert [(0,1), (0,1), (0,1), (0,6), (4,6), (4,6)] 8 :=
  ask [(0,1), (0,1), (0,1), (0,6), (4,6), (4,6)] 1 0 node3220 node3222
private theorem node3224 : Cert [(0,2), (0,2), (0,2), (0,6), (4,6), (4,6)] 9 :=
  ask [(0,2), (0,2), (0,2), (0,6), (4,6), (4,6)] 2 1 node3219 node3223
private theorem node3225 : Cert [(0,2), (0,2), (0,2), (0,6), (0,6), (0,6)] 10 :=
  ask [(0,2), (0,2), (0,2), (0,6), (0,6), (0,6)] 4 3 node3224 node3109
private theorem node3226 : Cert [(0,2), (0,2), (0,2), (0,6), (0,6), (0,6), (6,6)] 10 :=
  combine node3225 (move 6 (point 1))
private theorem node3227 : Cert [(0,2), (0,2), (0,2), (0,5), (0,5), (0,5), (5,5)] 9 :=
  combine node2505 (move 5 (point 1))
private theorem node3228 : Cert [(0,2), (1,2), (1,2), (3,4), (3,4), (3,4), (3,4)] 6 :=
  combine node129 (move 3 node76)
private theorem node3229 : Cert [(0,2), (1,2), (1,2), (1,2), (3,4), (3,4), (3,4)] 6 :=
  combine node414 (move 3 node11)
private theorem node3230 : Cert [(0,2), (1,2), (1,2), (1,4), (3,4), (3,4), (3,4)] 7 :=
  ask [(0,2), (1,2), (1,2), (1,4), (3,4), (3,4), (3,4)] 3 2 node3228 node3229
private theorem node3231 : Cert [(0,2), (1,2), (1,2), (1,4), (1,4), (1,4), (1,4)] 8 :=
  ask [(0,2), (1,2), (1,2), (1,4), (1,4), (1,4), (1,4)] 4 2 node3230 node2727
private theorem node3232 : Cert [(0,0), (0,2), (0,2), (0,2), (0,2)] 5 :=
  combine (point 1) node77
private theorem node3233 : Cert [(0,1), (0,3), (0,3), (0,3), (0,3)] 7 :=
  ask [(0,1), (0,3), (0,3), (0,3), (0,3)] 0 0 (move 1 node3232) node84
private theorem node3234 : Cert [(0,2), (0,4), (0,4), (0,4), (0,4)] 8 :=
  ask [(0,2), (0,4), (0,4), (0,4), (0,4)] 0 0 (move 1 node3233) node1407
private theorem node3235 : Cert [(0,0), (0,2), (0,4), (0,4), (0,4), (0,4)] 8 :=
  combine (point 1) node3234
private theorem node3236 : Cert [(0,0), (0,0), (0,2), (0,4), (0,4), (0,4), (0,4)] 8 :=
  combine (point 1) node3235
private theorem node3237 : Cert [(0,2), (0,2), (0,2), (0,4), (0,4), (0,4), (0,4)] 9 :=
  ask [(0,2), (0,2), (0,2), (0,4), (0,4), (0,4), (0,4)] 1 0 node3231 node3236
private theorem node3238 : Cert [(0,2), (0,2), (0,2), (0,5), (0,5), (0,5), (0,5)] 10 :=
  ask [(0,2), (0,2), (0,2), (0,5), (0,5), (0,5), (0,5)] 6 4 node3227 node3237
private theorem node3239 : Cert [(0,2), (0,2), (0,2), (0,6), (0,6), (0,6), (0,6)] 11 :=
  ask [(0,2), (0,2), (0,2), (0,6), (0,6), (0,6), (0,6)] 6 5 node3226 node3238
private theorem node3240 : Cert [(0,1), (1,1), (1,5), (1,5), (1,5), (1,5)] 8 :=
  combine node4 (move 1 node1407)
private theorem node3241 : Cert [(0,0), (0,0), (0,5), (0,5), (0,5), (0,5)] 8 :=
  combine (point 1) node2881
private theorem node3242 : Cert [(0,1), (0,1), (0,5), (0,5), (0,5), (0,5)] 9 :=
  ask [(0,1), (0,1), (0,5), (0,5), (0,5), (0,5)] 1 0 node3240 node3241
private theorem node3243 : Cert [(0,0), (0,6), (0,6), (0,6), (0,6)] 9 :=
  combine (point 1) node498
private theorem node3244 : Cert [(0,2), (0,6), (0,6), (0,6), (0,6)] 10 :=
  ask [(0,2), (0,6), (0,6), (0,6), (0,6)] 0 0 (move 1 node2882) node3243
private theorem node3245 : Cert [(0,0), (0,2), (0,6), (0,6), (0,6), (0,6)] 10 :=
  combine (point 1) node3244
private theorem node3246 : Cert [(0,2), (0,2), (0,6), (0,6), (0,6), (0,6)] 11 :=
  ask [(0,2), (0,2), (0,6), (0,6), (0,6), (0,6)] 0 0 (move 1 node3242) node3245
private theorem node3247 : Cert [(0,7), (0,7), (0,7), (0,7)] 10 :=
  ask [(0,7), (0,7), (0,7), (0,7)] 0 0 (move 1 node498) node2515
private theorem node3248 : Cert [(0,0), (0,7), (0,7), (0,7), (0,7)] 10 :=
  combine (point 1) node3247
private theorem node3249 : Cert [(0,3), (0,7), (0,7), (0,7), (0,7)] 11 :=
  ask [(0,3), (0,7), (0,7), (0,7), (0,7)] 0 0 (move 1 node3244) node3248
private theorem node3250 : Cert [(0,0), (0,3), (0,7), (0,7), (0,7), (0,7)] 11 :=
  combine (point 1) node3249
private theorem node3251 : Cert [(0,3), (0,3), (0,7), (0,7), (0,7), (0,7)] 12 :=
  ask [(0,3), (0,3), (0,7), (0,7), (0,7), (0,7)] 0 0 (move 1 node3246) node3250
private theorem node3252 : Cert [(0,0), (0,3), (0,3), (0,7), (0,7), (0,7), (0,7)] 12 :=
  combine (point 1) node3251
private theorem node3253 : Cert [(0,3), (0,3), (0,3), (0,7), (0,7), (0,7), (0,7)] 13 :=
  ask [(0,3), (0,3), (0,3), (0,7), (0,7), (0,7), (0,7)] 0 0 (move 1 node3239) node3252
private theorem node3254 : Cert [(0,3), (0,3), (0,3), (0,7), (0,7), (0,7), (0,7), (10,13)] 15 :=
  combine node3253 (move 10 node43)
private theorem node3255 : Cert [(0,3), (0,3), (0,3), (0,7), (0,7), (0,7), (0,7), (8,9)] 14 :=
  combine node3253 (move 8 node4)
private theorem node3256 : Cert [(0,0), (0,0), (0,4), (0,4), (0,4), (0,4), (0,4)] 8 :=
  combine (point 1) node1409
private theorem node3257 : Cert [(0,0), (0,0), (0,0), (0,4), (0,4), (0,4), (0,4), (0,4)] 8 :=
  combine (point 1) node3256
private theorem node3258 : Cert [(0,5), (0,5), (0,5), (0,5), (0,5)] 9 :=
  ask [(0,5), (0,5), (0,5), (0,5), (0,5)] 0 0 (move 1 node1408) node2881
private theorem node3259 : Cert [(0,0), (0,5), (0,5), (0,5), (0,5), (0,5)] 9 :=
  combine (point 1) node3258
private theorem node3260 : Cert [(0,1), (0,5), (0,5), (0,5), (0,5), (0,5)] 10 :=
  ask [(0,1), (0,5), (0,5), (0,5), (0,5), (0,5)] 0 0 (move 1 node1409) node3259
private theorem node3261 : Cert [(0,0), (0,1), (0,5), (0,5), (0,5), (0,5), (0,5)] 10 :=
  combine (point 1) node3260
private theorem node3262 : Cert [(0,1), (0,1), (0,5), (0,5), (0,5), (0,5), (0,5)] 11 :=
  ask [(0,1), (0,1), (0,5), (0,5), (0,5), (0,5), (0,5)] 0 0 (move 1 node3256) node3261
private theorem node3263 : Cert [(0,0), (0,1), (0,1), (0,5), (0,5), (0,5), (0,5), (0,5)] 11 :=
  combine (point 1) node3262
private theorem node3264 : Cert [(0,1), (0,1), (0,1), (0,5), (0,5), (0,5), (0,5), (0,5)] 12 :=
  ask [(0,1), (0,1), (0,1), (0,5), (0,5), (0,5), (0,5), (0,5)] 0 0 (move 1 node3257) node3263
private theorem node3265 : Cert [(0,6), (0,6), (0,6), (0,6), (0,6)] 10 :=
  ask [(0,6), (0,6), (0,6), (0,6), (0,6)] 0 0 (move 1 node3258) node3243
private theorem node3266 : Cert [(0,0), (0,6), (0,6), (0,6), (0,6), (0,6)] 10 :=
  combine (point 1) node3265
private theorem node3267 : Cert [(0,2), (0,6), (0,6), (0,6), (0,6), (0,6)] 11 :=
  ask [(0,2), (0,6), (0,6), (0,6), (0,6), (0,6)] 0 0 (move 1 node3260) node3266
private theorem node3268 : Cert [(0,0), (0,2), (0,6), (0,6), (0,6), (0,6), (0,6)] 11 :=
  combine (point 1) node3267
private theorem node3269 : Cert [(0,2), (0,2), (0,6), (0,6), (0,6), (0,6), (0,6)] 12 :=
  ask [(0,2), (0,2), (0,6), (0,6), (0,6), (0,6), (0,6)] 0 0 (move 1 node3262) node3268
private theorem node3270 : Cert [(0,0), (0,2), (0,2), (0,6), (0,6), (0,6), (0,6), (0,6)] 12 :=
  combine (point 1) node3269
private theorem node3271 : Cert [(0,2), (0,2), (0,2), (0,6), (0,6), (0,6), (0,6), (0,6)] 13 :=
  ask [(0,2), (0,2), (0,2), (0,6), (0,6), (0,6), (0,6), (0,6)] 0 0 (move 1 node3264) node3270
private theorem node3272 : Cert [(0,7), (0,7), (0,7), (0,7), (0,7)] 11 :=
  ask [(0,7), (0,7), (0,7), (0,7), (0,7)] 0 0 (move 1 node3265) node3248
private theorem node3273 : Cert [(0,0), (0,7), (0,7), (0,7), (0,7), (0,7)] 11 :=
  combine (point 1) node3272
private theorem node3274 : Cert [(0,3), (0,7), (0,7), (0,7), (0,7), (0,7)] 12 :=
  ask [(0,3), (0,7), (0,7), (0,7), (0,7), (0,7)] 0 0 (move 1 node3267) node3273
private theorem node3275 : Cert [(0,0), (0,3), (0,7), (0,7), (0,7), (0,7), (0,7)] 12 :=
  combine (point 1) node3274
private theorem node3276 : Cert [(0,3), (0,3), (0,7), (0,7), (0,7), (0,7), (0,7)] 13 :=
  ask [(0,3), (0,3), (0,7), (0,7), (0,7), (0,7), (0,7)] 0 0 (move 1 node3269) node3275
private theorem node3277 : Cert [(0,0), (0,3), (0,3), (0,7), (0,7), (0,7), (0,7), (0,7)] 13 :=
  combine (point 1) node3276
private theorem node3278 : Cert [(0,3), (0,3), (0,3), (0,7), (0,7), (0,7), (0,7), (0,7)] 14 :=
  ask [(0,3), (0,3), (0,3), (0,7), (0,7), (0,7), (0,7), (0,7)] 0 0 (move 1 node3271) node3277
private theorem node3279 : Cert [(0,3), (0,3), (0,3), (0,7), (0,7), (0,7), (0,7), (0,9)] 15 :=
  ask [(0,3), (0,3), (0,3), (0,7), (0,7), (0,7), (0,7), (0,9)] 7 7 node3255 node3278
private theorem node3280 : Cert [(0,3), (0,3), (0,3), (0,7), (0,7), (0,7), (0,7), (0,13)] 16 :=
  ask [(0,3), (0,3), (0,3), (0,7), (0,7), (0,7), (0,7), (0,13)] 7 9 node3254 node3279
private theorem node3281 : Cert [(0,3), (0,3), (0,3), (0,7), (0,9), (0,9), (0,9), (0,13)] 17 :=
  ask [(0,3), (0,3), (0,3), (0,7), (0,9), (0,9), (0,9), (0,13)] 6 7 node3217 node3280
private theorem node3282 : Cert [(0,3), (0,3), (0,3), (0,7), (0,13), (0,13), (0,13), (0,13)] 18 :=
  ask [(0,3), (0,3), (0,3), (0,7), (0,13), (0,13), (0,13), (0,13)] 6 9 node3128 node3281
private theorem node3283 : Cert [(0,7), (0,7), (0,7), (0,7), (0,13), (0,13), (0,13), (0,13)] 19 :=
  ask [(0,7), (0,7), (0,7), (0,7), (0,13), (0,13), (0,13), (0,13)] 2 3 node3096 node3282
private theorem node3284 : Cert [(0,0), (0,7), (0,7), (0,7), (0,7), (0,13), (0,13), (0,13), (0,13)] 19 :=
  combine (point 1) node3283
private theorem node3285 : Cert [(0,7), (0,7), (0,7), (0,7), (0,7), (0,13), (0,13), (0,13), (0,13)] 20 :=
  ask [(0,7), (0,7), (0,7), (0,7), (0,7), (0,13), (0,13), (0,13), (0,13)] 0 0 (move 1 node3014) node3284
private theorem node3286 : Cert [(0,7), (0,7), (0,7), (0,7), (0,7), (0,15), (0,15), (0,15), (0,15)] 21 :=
  ask [(0,7), (0,7), (0,7), (0,7), (0,7), (0,15), (0,15), (0,15), (0,15)] 8 13 node2624 node3285
private theorem node3287 : Cert [(0,15), (0,15), (0,15), (0,15), (0,15), (0,15), (0,15), (0,15), (0,15)] 22 :=
  ask [(0,15), (0,15), (0,15), (0,15), (0,15), (0,15), (0,15), (0,15), (0,15)] 4 7 node1962 node3286

theorem upper : CanMerge 9 15 22 := solve node3287

end TapeMerge.Nine

/-- A deterministic tree saves a comparison at the exceptional pair in §6.1. -/
public theorem TapeMerge.canMerge_nine : TapeMerge.CanMerge 9 15 22 :=
  TapeMerge.Nine.upper
