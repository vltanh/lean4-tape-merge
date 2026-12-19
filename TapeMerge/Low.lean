module

public import TapeMerge.Band

/-!
# Low values of the affine excess

A prefix of size x,y with a shared B removes x keys of A and y−1 keys of B.
The cuts used at the two ends increase the excess 19n−31m by at most 48
each. The middle then admits the unmarked bound with both private bits.
-/

@[expose] public section

namespace TapeMerge

namespace Low

def bit : Edge := ⟨1, 0, 0⟩

def state (m n : ℕ) (a b : Edge) (d : ℕ) : State := ⟨m, n, a, b, m + n - 1 - d⟩

def edge (a : Edge) : Bool := a.i ≤ 5 && (a.j == 0 || 1 ≤ a.i)

/-- The last B of the prefix is shared if its right bit is set. -/
def q (l : State) : ℕ := l.n - l.b.bit

def loss (l : State) : ℕ := l.m + q l - l.s

def cut (a : Edge) (l : State) : Bool :=
  edge a && l.good && l.m ≤ 4 && l.n ≤ 8 && l.b.bit ≤ 1 && l.b.bit ≤ l.n &&
  31 * l.m ≤ 19 * q l + 48 &&
  a.bit ≤ (if l.m = 0 then q l + 1 else l.a.bit) &&
  a.j ≤ (if a.i ≤ l.m then l.a.floor a.i else q l)

private theorem good {a b : Edge} {m n d : ℕ} (ha : edge a = true) (hb : edge b = true)
    (hm : 5 ≤ m) : (state m n a b d).good = true := by
  simp only [state]
  simp only [edge, State.good, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at ha hb ⊢
  constructor <;> omega

private theorem remove {a b : Edge} {l : State} {m n d e : ℕ}
    (ok : cut a l = true) (hb : edge b = true) (hm : 22 ≤ m) (hn : 8 ≤ n)
    (pay : loss l + e ≤ d) (hl : l.Holds)
    (hr : (state (m - l.m) (n - q l) bit b e).Holds) :
    (state m n a b d).Holds := by
  simp only [cut, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha, gl⟩, hx⟩, hy⟩, hc⟩, hcy⟩, _⟩, first⟩, mark⟩ := ok
  have gp : (state m n a b d).good = true := good ha hb (by omega)
  have gr : (state (m - l.m) (n - q l) bit b e).good = true := good rfl hb (by omega)
  have hi : b.i ≤ m - l.m := by
    simp only [edge, Bool.and_eq_true, decide_eq_true_eq] at hb
    omega
  have hq : q l + l.b.bit = l.n := by unfold q; omega
  have hsub : n - (n - q l) = q l := by omega
  have floor (i : ℕ) : bit.floor i = 0 := by simp [Edge.floor, bit]
  have last : b.floor b.i = b.j := by simp [Edge.floor]
  unfold loss at pay
  apply State.voluntary _ (.pair l (state (m - l.m) (n - q l) bit b e)) ⟨hl, hr⟩
  simp only [Move.check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  simp only [Move.first, Move.last, Move.shared, Move.floor, Move.rFloor,
    Move.left, Move.right, gp, gl, gr, true_and]
  simp only [state, ite_eq_left hi, hsub, floor, last, Nat.add_zero, show bit.bit = 1 from rfl]
  repeat' first | apply And.intro | assumption | omega
  change b.bit ≤ if m - l.m = 0 then n - l.n + l.b.bit else b.bit
  split <;> omega

end Low

open Low

/-- The unmarked target with B at both ends of the intended word. -/
def lowBB (m n : ℕ) : State := state m n bit bit 0

def LowBase : Prop :=
  ∀ m n, 18 ≤ m → m < 26 → m < n → 19 * n + 14 ≤ 31 * m → (lowBB m n).Holds

def LowIH (m n : ℕ) : Prop :=
  ∀ u v, u + v < m + n → 26 ≤ u → u < v → 31 * u ≤ 19 * v + 110 →
    19 * v + 14 ≤ 31 * u → (lowBB u v).Holds

/-- Sharing the last B of an alternating prefix of size 1,2 increases the
excess by 12 and preserves the length difference. -/
theorem lowBB_holds {m n u v : ℕ} (small : LowBase) (ih : LowIH m n)
    (hle : u + v ≤ m + n) (hu : 18 ≤ u) (hv : u < v) (hw : 19 * v + 14 ≤ 31 * u)
    (lo : u + v < m + n ∨ 19 * v + 110 < 31 * u) : (lowBB u v).Holds := by
  induction u using Nat.strong_induction_on generalizing v with
  | ind u recu =>
    by_cases hs : u < 26
    · exact small u v hu hs hv hw
    by_cases hh : 31 * u ≤ 19 * v + 110
    · exact ih u v (by omega) (by omega) hv hh hw
    have h := recu (u - 1) (by omega) (v := v - 1) (by omega) (by omega) (by omega)
      (by omega) (Or.inl (by omega))
    exact Low.remove (a := bit) (b := bit) (l := lowBB 1 2) (e := 0) rfl rfl
      (by omega) (by omega) (by decide) (State.alt _ 0 rfl) h

/-- Both prefix states use coordinates read from the end they remove.
An unmarked end can use an empty prefix. -/
def lowCheck (f : Band) (l r : State) : Bool :=
  cut f.a l && cut f.b r && loss l + loss r ≤ f.d &&
  1 + q l + q r ≤ f.gap + l.m + r.m

theorem lowBound {f : Band} {l r : State} {m n : ℕ}
    (ok : lowCheck f l r = true) (hl : l.Holds) (hr : r.Holds)
    (small : LowBase) (ih : LowIH m n) (hf : f.fits m n) (hn : 19 * n + 110 < 31 * m) :
    (f.atSize m n).Holds := by
  simp only [lowCheck, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨cl, cr⟩, pay⟩, gap⟩ := ok
  obtain ⟨hm, hgap, _⟩ := hf
  have left := cl
  have right := cr
  simp only [cut, Bool.and_eq_true, decide_eq_true_eq] at left right
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, xl⟩, yl⟩, _⟩, _⟩, el⟩, _⟩, _⟩ := left
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hb, _⟩, xr⟩, yr⟩, _⟩, _⟩, er⟩, _⟩, _⟩ := right
  have ql : q l ≤ l.n := Nat.sub_le _ _
  have qr : q r ≤ r.n := Nat.sub_le _ _
  have mid : (lowBB (m - l.m - r.m) (n - q l - q r)).Holds := by
    apply lowBB_holds small ih <;> omega
  have h : (state (m - l.m) (n - q l) f.b bit (loss r)).Holds :=
    Low.remove (e := 0) cr rfl (by omega) (by omega) le_rfl hr mid
  exact Low.remove cl hb (by omega) (by omega) pay hl
    (h.flip (Low.good hb rfl (by omega)))

end TapeMerge
