module

public import TapeMerge.Families
public import TapeMerge.Low
public import TapeMerge.Tables.Cases00

@[expose] public section
namespace TapeMerge.Tables

set_option maxRecDepth 8000
set_option maxHeartbeats 0

def LowCases (f : Band) : Prop :=
  ∀ m n, f.fits m n → 19*n+110 < 31*m → LowBase → LowIH m n → (f.atSize m n).Holds

theorem low0 : LowCases b0 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl (State.pure _ rfl) (State.pure _ rfl) sm ih hf hn

theorem low1 : LowCases b1 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl (State.pure _ rfl) (State.pure _ rfl) sm ih hf hn

theorem low2 : LowCases b2 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl (State.pure _ rfl) (State.pure _ rfl) sm ih hf hn

theorem low3 : LowCases b3 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl (State.pure _ rfl) (State.pure _ rfl) sm ih hf hn

theorem low4 : LowCases b4 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl (State.pure _ rfl) (State.pure _ rfl) sm ih hf hn

theorem low5 : LowCases b5 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl (State.pure _ rfl) (State.pure _ rfl) sm ih hf hn

theorem low6 : LowCases b6 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl (State.pure _ rfl) (State.pure _ rfl) sm ih hf hn

theorem low7 : LowCases b7 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl (State.pure _ rfl) (State.pure _ rfl) sm ih hf hn

theorem low8 : LowCases b8 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl (State.pure _ rfl) (State.pure _ rfl) sm ih hf hn

theorem low9 : LowCases b9 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl (State.pure _ rfl) (State.pure _ rfl) sm ih hf hn

theorem low10 : LowCases b10 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl (State.pure _ rfl) (State.pure _ rfl) sm ih hf hn

theorem low11 : LowCases b11 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl (State.pure _ rfl) (State.pure _ rfl) sm ih hf hn

theorem low12 : LowCases b12 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl (State.pure _ rfl) (State.pure _ rfl) sm ih hf hn

theorem low13 : LowCases b13 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl (State.pure _ rfl) (State.pure _ rfl) sm ih hf hn

theorem low14 : LowCases b14 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl (State.pure _ rfl) (State.pure _ rfl) sm ih hf hn

theorem low15 : LowCases b15 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl (State.pure _ rfl) (State.pure _ rfl) sm ih hf hn

theorem low16 : LowCases b16 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl (State.pure _ rfl) s2238 sm ih hf hn

theorem low17 : LowCases b17 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl (State.pure _ rfl) s2238 sm ih hf hn

theorem low18 : LowCases b18 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl (State.pure _ rfl) s2238 sm ih hf hn

theorem low19 : LowCases b19 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl (State.pure _ rfl) s2239 sm ih hf hn

theorem low20 : LowCases b20 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl (State.pure _ rfl) s2239 sm ih hf hn

theorem low21 : LowCases b21 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl (State.pure _ rfl) s2239 sm ih hf hn

theorem low22 : LowCases b22 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨3, 7, ⟨1,0,0⟩, ⟨0,0,0⟩, 8⟩) rfl (State.pure _ rfl) s1133 sm ih hf hn

theorem low23 : LowCases b23 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨3, 7, ⟨1,0,0⟩, ⟨0,0,0⟩, 8⟩) rfl (State.pure _ rfl) s1133 sm ih hf hn

theorem low24 : LowCases b24 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨3, 7, ⟨1,0,0⟩, ⟨0,0,0⟩, 8⟩) rfl (State.pure _ rfl) s1133 sm ih hf hn

theorem low25 : LowCases b25 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨2, 5, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) rfl (State.pure _ rfl) s636 sm ih hf hn

theorem low26 : LowCases b26 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨2, 5, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) rfl (State.pure _ rfl) s636 sm ih hf hn

theorem low27 : LowCases b27 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨2, 5, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) rfl (State.pure _ rfl) s636 sm ih hf hn

theorem low28 : LowCases b28 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) rfl (State.pure _ rfl) s1137 sm ih hf hn

theorem low29 : LowCases b29 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) rfl (State.pure _ rfl) s1137 sm ih hf hn

theorem low30 : LowCases b30 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) rfl (State.pure _ rfl) s1137 sm ih hf hn

theorem low31 : LowCases b31 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨3, 5, ⟨1,0,0⟩, ⟨0,0,0⟩, 7⟩) rfl (State.pure _ rfl) s830 sm ih hf hn

theorem low32 : LowCases b32 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨3, 5, ⟨1,0,0⟩, ⟨0,0,0⟩, 7⟩) rfl (State.pure _ rfl) s830 sm ih hf hn

theorem low33 : LowCases b33 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨3, 5, ⟨1,0,0⟩, ⟨0,0,0⟩, 7⟩) rfl (State.pure _ rfl) s830 sm ih hf hn

theorem low34 : LowCases b34 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) rfl (State.pure _ rfl) s418 sm ih hf hn

theorem low35 : LowCases b35 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) rfl (State.pure _ rfl) s418 sm ih hf hn

theorem low36 : LowCases b36 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) rfl (State.pure _ rfl) s418 sm ih hf hn

theorem low37 : LowCases b37 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) rfl (State.pure _ rfl) s26 sm ih hf hn

theorem low38 : LowCases b38 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) rfl (State.pure _ rfl) s26 sm ih hf hn

theorem low39 : LowCases b39 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) rfl (State.pure _ rfl) s26 sm ih hf hn

theorem low40 : LowCases b40 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨3, 4, ⟨1,0,0⟩, ⟨0,0,0⟩, 6⟩) rfl (State.pure _ rfl) s422 sm ih hf hn

theorem low41 : LowCases b41 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨3, 4, ⟨1,0,0⟩, ⟨0,0,0⟩, 6⟩) rfl (State.pure _ rfl) s422 sm ih hf hn

theorem low42 : LowCases b42 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨3, 4, ⟨1,0,0⟩, ⟨0,0,0⟩, 6⟩) rfl (State.pure _ rfl) s422 sm ih hf hn

theorem low43 : LowCases b43 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨3, 4, ⟨0,0,0⟩, ⟨1,0,0⟩, 6⟩) rfl (State.pure _ rfl) s19 sm ih hf hn

theorem low44 : LowCases b44 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨3, 4, ⟨0,0,0⟩, ⟨1,0,0⟩, 6⟩) rfl (State.pure _ rfl) s19 sm ih hf hn

theorem low45 : LowCases b45 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨3, 4, ⟨0,0,0⟩, ⟨1,0,0⟩, 6⟩) rfl (State.pure _ rfl) s19 sm ih hf hn

theorem low46 : LowCases b46 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨2, 4, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) rfl (State.pure _ rfl) s536 sm ih hf hn

theorem low47 : LowCases b47 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨2, 4, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) rfl (State.pure _ rfl) s536 sm ih hf hn

theorem low48 : LowCases b48 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨2, 4, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) rfl (State.pure _ rfl) s536 sm ih hf hn

theorem low49 : LowCases b49 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) rfl (State.pure _ rfl) s13 sm ih hf hn

theorem low50 : LowCases b50 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) rfl (State.pure _ rfl) s13 sm ih hf hn

theorem low51 : LowCases b51 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) rfl (State.pure _ rfl) s13 sm ih hf hn

theorem low52 : LowCases b52 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨1, 2, ⟨1,0,0⟩, ⟨0,0,0⟩, 2⟩) rfl (State.pure _ rfl) s413 sm ih hf hn

theorem low53 : LowCases b53 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨1, 2, ⟨1,0,0⟩, ⟨0,0,0⟩, 2⟩) rfl (State.pure _ rfl) s413 sm ih hf hn

theorem low54 : LowCases b54 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨1, 2, ⟨1,0,0⟩, ⟨0,0,0⟩, 2⟩) rfl (State.pure _ rfl) s413 sm ih hf hn

theorem low55 : LowCases b55 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) rfl (State.pure _ rfl) s26 sm ih hf hn

theorem low56 : LowCases b56 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) rfl (State.pure _ rfl) s26 sm ih hf hn

theorem low57 : LowCases b57 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) rfl (State.pure _ rfl) s26 sm ih hf hn

theorem low58 : LowCases b58 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl (State.pure _ rfl) (State.pure _ rfl) sm ih hf hn

theorem low59 : LowCases b59 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl (State.pure _ rfl) (State.pure _ rfl) sm ih hf hn

theorem low60 : LowCases b60 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl (State.pure _ rfl) (State.pure _ rfl) sm ih hf hn

theorem low61 : LowCases b61 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl (State.pure _ rfl) (State.pure _ rfl) sm ih hf hn

theorem low62 : LowCases b62 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl (State.pure _ rfl) (State.pure _ rfl) sm ih hf hn

theorem low63 : LowCases b63 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl (State.pure _ rfl) (State.pure _ rfl) sm ih hf hn

theorem low64 : LowCases b64 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl (State.pure _ rfl) (State.pure _ rfl) sm ih hf hn

theorem low65 : LowCases b65 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl (State.pure _ rfl) (State.pure _ rfl) sm ih hf hn

theorem low66 : LowCases b66 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl (State.pure _ rfl) (State.pure _ rfl) sm ih hf hn

theorem low67 : LowCases b67 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl (State.pure _ rfl) (State.pure _ rfl) sm ih hf hn

theorem low68 : LowCases b68 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl (State.pure _ rfl) (State.pure _ rfl) sm ih hf hn

theorem low69 : LowCases b69 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl (State.pure _ rfl) (State.pure _ rfl) sm ih hf hn

theorem low70 : LowCases b70 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl (State.pure _ rfl) (State.pure _ rfl) sm ih hf hn

theorem low71 : LowCases b71 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl (State.pure _ rfl) (State.pure _ rfl) sm ih hf hn

theorem low72 : LowCases b72 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl (State.pure _ rfl) (State.pure _ rfl) sm ih hf hn

theorem low73 : LowCases b73 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl (State.pure _ rfl) (State.pure _ rfl) sm ih hf hn

theorem low74 : LowCases b74 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl (State.pure _ rfl) s2238 sm ih hf hn

theorem low75 : LowCases b75 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl (State.pure _ rfl) s2238 sm ih hf hn

theorem low76 : LowCases b76 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl (State.pure _ rfl) s2238 sm ih hf hn

theorem low77 : LowCases b77 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl (State.pure _ rfl) s2238 sm ih hf hn

theorem low78 : LowCases b78 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl (State.pure _ rfl) s2239 sm ih hf hn

theorem low79 : LowCases b79 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl (State.pure _ rfl) s2239 sm ih hf hn

theorem low80 : LowCases b80 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl (State.pure _ rfl) s2239 sm ih hf hn

theorem low81 : LowCases b81 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl (State.pure _ rfl) s2239 sm ih hf hn

theorem low82 : LowCases b82 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨3, 7, ⟨1,0,0⟩, ⟨0,0,0⟩, 8⟩) rfl (State.pure _ rfl) s1133 sm ih hf hn

theorem low83 : LowCases b83 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨3, 7, ⟨1,0,0⟩, ⟨0,0,0⟩, 8⟩) rfl (State.pure _ rfl) s1133 sm ih hf hn

theorem low84 : LowCases b84 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨3, 7, ⟨1,0,0⟩, ⟨0,0,0⟩, 8⟩) rfl (State.pure _ rfl) s1133 sm ih hf hn

theorem low85 : LowCases b85 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨2, 5, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) rfl (State.pure _ rfl) s636 sm ih hf hn

theorem low86 : LowCases b86 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨2, 5, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) rfl (State.pure _ rfl) s636 sm ih hf hn

theorem low87 : LowCases b87 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨2, 5, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) rfl (State.pure _ rfl) s636 sm ih hf hn

theorem low88 : LowCases b88 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) rfl (State.pure _ rfl) s1137 sm ih hf hn

theorem low89 : LowCases b89 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) rfl (State.pure _ rfl) s1137 sm ih hf hn

theorem low90 : LowCases b90 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) rfl (State.pure _ rfl) s1137 sm ih hf hn

theorem low91 : LowCases b91 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) rfl (State.pure _ rfl) s1137 sm ih hf hn

theorem low92 : LowCases b92 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨3, 5, ⟨1,0,0⟩, ⟨0,0,0⟩, 7⟩) rfl (State.pure _ rfl) s830 sm ih hf hn

theorem low93 : LowCases b93 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨3, 5, ⟨1,0,0⟩, ⟨0,0,0⟩, 7⟩) rfl (State.pure _ rfl) s830 sm ih hf hn

theorem low94 : LowCases b94 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨3, 5, ⟨1,0,0⟩, ⟨0,0,0⟩, 7⟩) rfl (State.pure _ rfl) s830 sm ih hf hn

theorem low95 : LowCases b95 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) rfl (State.pure _ rfl) s418 sm ih hf hn

theorem low96 : LowCases b96 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) rfl (State.pure _ rfl) s418 sm ih hf hn

theorem low97 : LowCases b97 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) rfl (State.pure _ rfl) s418 sm ih hf hn

theorem low98 : LowCases b98 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) rfl (State.pure _ rfl) s418 sm ih hf hn

theorem low99 : LowCases b99 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) rfl (State.pure _ rfl) s26 sm ih hf hn

theorem low100 : LowCases b100 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) rfl (State.pure _ rfl) s26 sm ih hf hn

theorem low101 : LowCases b101 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) rfl (State.pure _ rfl) s26 sm ih hf hn

theorem low102 : LowCases b102 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) rfl (State.pure _ rfl) s26 sm ih hf hn

theorem low103 : LowCases b103 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨3, 4, ⟨1,0,0⟩, ⟨0,0,0⟩, 6⟩) rfl (State.pure _ rfl) s422 sm ih hf hn

theorem low104 : LowCases b104 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨3, 4, ⟨1,0,0⟩, ⟨0,0,0⟩, 6⟩) rfl (State.pure _ rfl) s422 sm ih hf hn

theorem low105 : LowCases b105 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨3, 4, ⟨1,0,0⟩, ⟨0,0,0⟩, 6⟩) rfl (State.pure _ rfl) s422 sm ih hf hn

theorem low106 : LowCases b106 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨3, 4, ⟨0,0,0⟩, ⟨1,0,0⟩, 6⟩) rfl (State.pure _ rfl) s19 sm ih hf hn

theorem low107 : LowCases b107 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨3, 4, ⟨0,0,0⟩, ⟨1,0,0⟩, 6⟩) rfl (State.pure _ rfl) s19 sm ih hf hn

theorem low108 : LowCases b108 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨3, 4, ⟨0,0,0⟩, ⟨1,0,0⟩, 6⟩) rfl (State.pure _ rfl) s19 sm ih hf hn

theorem low109 : LowCases b109 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨2, 4, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) rfl (State.pure _ rfl) s536 sm ih hf hn

theorem low110 : LowCases b110 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨2, 4, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) rfl (State.pure _ rfl) s536 sm ih hf hn

theorem low111 : LowCases b111 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨2, 4, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) rfl (State.pure _ rfl) s536 sm ih hf hn

theorem low112 : LowCases b112 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) rfl (State.pure _ rfl) s13 sm ih hf hn

theorem low113 : LowCases b113 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) rfl (State.pure _ rfl) s13 sm ih hf hn

theorem low114 : LowCases b114 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) rfl (State.pure _ rfl) s13 sm ih hf hn

theorem low115 : LowCases b115 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) rfl (State.pure _ rfl) s13 sm ih hf hn

theorem low116 : LowCases b116 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨1, 2, ⟨1,0,0⟩, ⟨0,0,0⟩, 2⟩) rfl (State.pure _ rfl) s413 sm ih hf hn

theorem low117 : LowCases b117 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨1, 2, ⟨1,0,0⟩, ⟨0,0,0⟩, 2⟩) rfl (State.pure _ rfl) s413 sm ih hf hn

theorem low118 : LowCases b118 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨1, 2, ⟨1,0,0⟩, ⟨0,0,0⟩, 2⟩) rfl (State.pure _ rfl) s413 sm ih hf hn

theorem low119 : LowCases b119 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) rfl (State.pure _ rfl) s26 sm ih hf hn

theorem low120 : LowCases b120 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) rfl (State.pure _ rfl) s26 sm ih hf hn

theorem low121 : LowCases b121 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) (r := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) rfl (State.pure _ rfl) s26 sm ih hf hn

theorem low122 : LowCases b122 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s2238 (State.pure _ rfl) sm ih hf hn

theorem low123 : LowCases b123 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s2238 (State.pure _ rfl) sm ih hf hn

theorem low124 : LowCases b124 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s2238 (State.pure _ rfl) sm ih hf hn

theorem low125 : LowCases b125 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s2238 (State.pure _ rfl) sm ih hf hn

theorem low126 : LowCases b126 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s2238 (State.pure _ rfl) sm ih hf hn

theorem low127 : LowCases b127 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s2238 (State.pure _ rfl) sm ih hf hn

theorem low128 : LowCases b128 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s2238 (State.pure _ rfl) sm ih hf hn

theorem low129 : LowCases b129 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl s2238 s2238 sm ih hf hn

theorem low130 : LowCases b130 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl s2238 s2239 sm ih hf hn

theorem low131 : LowCases b131 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨3, 7, ⟨1,0,0⟩, ⟨0,0,0⟩, 8⟩) rfl s2238 s1133 sm ih hf hn

theorem low132 : LowCases b132 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨2, 5, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) rfl s2238 s636 sm ih hf hn

theorem low133 : LowCases b133 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) rfl s2238 s1137 sm ih hf hn

theorem low134 : LowCases b134 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨3, 5, ⟨1,0,0⟩, ⟨0,0,0⟩, 7⟩) rfl s2238 s830 sm ih hf hn

theorem low135 : LowCases b135 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) rfl s2238 s418 sm ih hf hn

theorem low136 : LowCases b136 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) rfl s2238 s26 sm ih hf hn

theorem low137 : LowCases b137 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨3, 4, ⟨1,0,0⟩, ⟨0,0,0⟩, 6⟩) rfl s2238 s422 sm ih hf hn

theorem low138 : LowCases b138 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨3, 4, ⟨0,0,0⟩, ⟨1,0,0⟩, 6⟩) rfl s2238 s19 sm ih hf hn

theorem low139 : LowCases b139 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨2, 4, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) rfl s2238 s536 sm ih hf hn

theorem low140 : LowCases b140 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) rfl s2238 s13 sm ih hf hn

theorem low141 : LowCases b141 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨1, 2, ⟨1,0,0⟩, ⟨0,0,0⟩, 2⟩) rfl s2238 s413 sm ih hf hn

theorem low142 : LowCases b142 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) rfl s2238 s26 sm ih hf hn

theorem low143 : LowCases b143 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s2239 (State.pure _ rfl) sm ih hf hn

theorem low144 : LowCases b144 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s2239 (State.pure _ rfl) sm ih hf hn

theorem low145 : LowCases b145 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s2239 (State.pure _ rfl) sm ih hf hn

theorem low146 : LowCases b146 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s2239 (State.pure _ rfl) sm ih hf hn

theorem low147 : LowCases b147 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s2239 (State.pure _ rfl) sm ih hf hn

theorem low148 : LowCases b148 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s2239 (State.pure _ rfl) sm ih hf hn

theorem low149 : LowCases b149 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s2239 (State.pure _ rfl) sm ih hf hn

theorem low150 : LowCases b150 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl s2239 s2238 sm ih hf hn

theorem low151 : LowCases b151 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl s2239 s2239 sm ih hf hn

theorem low152 : LowCases b152 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨3, 7, ⟨1,0,0⟩, ⟨0,0,0⟩, 8⟩) rfl s2239 s1133 sm ih hf hn

theorem low153 : LowCases b153 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨2, 5, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) rfl s2239 s636 sm ih hf hn

theorem low154 : LowCases b154 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) rfl s2239 s1137 sm ih hf hn

theorem low155 : LowCases b155 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨3, 5, ⟨1,0,0⟩, ⟨0,0,0⟩, 7⟩) rfl s2239 s830 sm ih hf hn

theorem low156 : LowCases b156 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) rfl s2239 s418 sm ih hf hn

theorem low157 : LowCases b157 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) rfl s2239 s26 sm ih hf hn

theorem low158 : LowCases b158 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨3, 4, ⟨1,0,0⟩, ⟨0,0,0⟩, 6⟩) rfl s2239 s422 sm ih hf hn

theorem low159 : LowCases b159 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨3, 4, ⟨0,0,0⟩, ⟨1,0,0⟩, 6⟩) rfl s2239 s19 sm ih hf hn

theorem low160 : LowCases b160 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨2, 4, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) rfl s2239 s536 sm ih hf hn

theorem low161 : LowCases b161 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) rfl s2239 s13 sm ih hf hn

theorem low162 : LowCases b162 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨1, 2, ⟨1,0,0⟩, ⟨0,0,0⟩, 2⟩) rfl s2239 s413 sm ih hf hn

theorem low163 : LowCases b163 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) (r := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) rfl s2239 s26 sm ih hf hn

theorem low164 : LowCases b164 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 7, ⟨1,0,0⟩, ⟨0,0,0⟩, 8⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s1133 (State.pure _ rfl) sm ih hf hn

theorem low165 : LowCases b165 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 7, ⟨1,0,0⟩, ⟨0,0,0⟩, 8⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s1133 (State.pure _ rfl) sm ih hf hn

theorem low166 : LowCases b166 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 7, ⟨1,0,0⟩, ⟨0,0,0⟩, 8⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s1133 (State.pure _ rfl) sm ih hf hn

theorem low167 : LowCases b167 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 7, ⟨1,0,0⟩, ⟨0,0,0⟩, 8⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s1133 (State.pure _ rfl) sm ih hf hn

theorem low168 : LowCases b168 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 7, ⟨1,0,0⟩, ⟨0,0,0⟩, 8⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s1133 (State.pure _ rfl) sm ih hf hn

theorem low169 : LowCases b169 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 7, ⟨1,0,0⟩, ⟨0,0,0⟩, 8⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s1133 (State.pure _ rfl) sm ih hf hn

theorem low170 : LowCases b170 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 7, ⟨1,0,0⟩, ⟨0,0,0⟩, 8⟩) (r := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl s1133 s2238 sm ih hf hn

theorem low171 : LowCases b171 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 7, ⟨1,0,0⟩, ⟨0,0,0⟩, 8⟩) (r := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl s1133 s2239 sm ih hf hn

theorem low172 : LowCases b172 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 7, ⟨1,0,0⟩, ⟨0,0,0⟩, 8⟩) (r := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) rfl s1133 s1137 sm ih hf hn

theorem low173 : LowCases b173 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 7, ⟨1,0,0⟩, ⟨0,0,0⟩, 8⟩) (r := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) rfl s1133 s418 sm ih hf hn

theorem low174 : LowCases b174 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 7, ⟨1,0,0⟩, ⟨0,0,0⟩, 8⟩) (r := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) rfl s1133 s26 sm ih hf hn

theorem low175 : LowCases b175 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 7, ⟨1,0,0⟩, ⟨0,0,0⟩, 8⟩) (r := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) rfl s1133 s13 sm ih hf hn

theorem low176 : LowCases b176 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 5, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s636 (State.pure _ rfl) sm ih hf hn

theorem low177 : LowCases b177 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 5, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s636 (State.pure _ rfl) sm ih hf hn

theorem low178 : LowCases b178 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 5, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s636 (State.pure _ rfl) sm ih hf hn

theorem low179 : LowCases b179 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 5, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s636 (State.pure _ rfl) sm ih hf hn

theorem low180 : LowCases b180 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 5, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s636 (State.pure _ rfl) sm ih hf hn

theorem low181 : LowCases b181 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 5, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s636 (State.pure _ rfl) sm ih hf hn

theorem low182 : LowCases b182 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 5, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) (r := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl s636 s2238 sm ih hf hn

theorem low183 : LowCases b183 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 5, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) (r := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl s636 s2239 sm ih hf hn

theorem low184 : LowCases b184 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 5, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) (r := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) rfl s636 s1137 sm ih hf hn

theorem low185 : LowCases b185 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 5, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) (r := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) rfl s636 s418 sm ih hf hn

theorem low186 : LowCases b186 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 5, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) (r := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) rfl s636 s26 sm ih hf hn

theorem low187 : LowCases b187 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 5, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) (r := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) rfl s636 s13 sm ih hf hn

theorem low188 : LowCases b188 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s1137 (State.pure _ rfl) sm ih hf hn

theorem low189 : LowCases b189 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s1137 (State.pure _ rfl) sm ih hf hn

theorem low190 : LowCases b190 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s1137 (State.pure _ rfl) sm ih hf hn

theorem low191 : LowCases b191 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s1137 (State.pure _ rfl) sm ih hf hn

theorem low192 : LowCases b192 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s1137 (State.pure _ rfl) sm ih hf hn

theorem low193 : LowCases b193 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s1137 (State.pure _ rfl) sm ih hf hn

theorem low194 : LowCases b194 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s1137 (State.pure _ rfl) sm ih hf hn

theorem low195 : LowCases b195 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) (r := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl s1137 s2238 sm ih hf hn

theorem low196 : LowCases b196 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) (r := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl s1137 s2239 sm ih hf hn

theorem low197 : LowCases b197 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) (r := ⟨3, 7, ⟨1,0,0⟩, ⟨0,0,0⟩, 8⟩) rfl s1137 s1133 sm ih hf hn

theorem low198 : LowCases b198 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) (r := ⟨2, 5, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) rfl s1137 s636 sm ih hf hn

theorem low199 : LowCases b199 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) (r := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) rfl s1137 s1137 sm ih hf hn

theorem low200 : LowCases b200 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) (r := ⟨3, 5, ⟨1,0,0⟩, ⟨0,0,0⟩, 7⟩) rfl s1137 s830 sm ih hf hn

theorem low201 : LowCases b201 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) (r := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) rfl s1137 s418 sm ih hf hn

theorem low202 : LowCases b202 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) (r := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) rfl s1137 s26 sm ih hf hn

theorem low203 : LowCases b203 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) (r := ⟨3, 4, ⟨1,0,0⟩, ⟨0,0,0⟩, 6⟩) rfl s1137 s422 sm ih hf hn

theorem low204 : LowCases b204 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) (r := ⟨3, 4, ⟨0,0,0⟩, ⟨1,0,0⟩, 6⟩) rfl s1137 s19 sm ih hf hn

theorem low205 : LowCases b205 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) (r := ⟨2, 4, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) rfl s1137 s536 sm ih hf hn

theorem low206 : LowCases b206 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) (r := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) rfl s1137 s13 sm ih hf hn

theorem low207 : LowCases b207 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) (r := ⟨1, 2, ⟨1,0,0⟩, ⟨0,0,0⟩, 2⟩) rfl s1137 s413 sm ih hf hn

theorem low208 : LowCases b208 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) (r := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) rfl s1137 s26 sm ih hf hn

theorem low209 : LowCases b209 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 5, ⟨1,0,0⟩, ⟨0,0,0⟩, 7⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s830 (State.pure _ rfl) sm ih hf hn

theorem low210 : LowCases b210 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 5, ⟨1,0,0⟩, ⟨0,0,0⟩, 7⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s830 (State.pure _ rfl) sm ih hf hn

theorem low211 : LowCases b211 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 5, ⟨1,0,0⟩, ⟨0,0,0⟩, 7⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s830 (State.pure _ rfl) sm ih hf hn

theorem low212 : LowCases b212 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 5, ⟨1,0,0⟩, ⟨0,0,0⟩, 7⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s830 (State.pure _ rfl) sm ih hf hn

theorem low213 : LowCases b213 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 5, ⟨1,0,0⟩, ⟨0,0,0⟩, 7⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s830 (State.pure _ rfl) sm ih hf hn

theorem low214 : LowCases b214 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 5, ⟨1,0,0⟩, ⟨0,0,0⟩, 7⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s830 (State.pure _ rfl) sm ih hf hn

theorem low215 : LowCases b215 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 5, ⟨1,0,0⟩, ⟨0,0,0⟩, 7⟩) (r := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl s830 s2238 sm ih hf hn

theorem low216 : LowCases b216 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 5, ⟨1,0,0⟩, ⟨0,0,0⟩, 7⟩) (r := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl s830 s2239 sm ih hf hn

theorem low217 : LowCases b217 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 5, ⟨1,0,0⟩, ⟨0,0,0⟩, 7⟩) (r := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) rfl s830 s1137 sm ih hf hn

theorem low218 : LowCases b218 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 5, ⟨1,0,0⟩, ⟨0,0,0⟩, 7⟩) (r := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) rfl s830 s418 sm ih hf hn

theorem low219 : LowCases b219 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 5, ⟨1,0,0⟩, ⟨0,0,0⟩, 7⟩) (r := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) rfl s830 s26 sm ih hf hn

theorem low220 : LowCases b220 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 5, ⟨1,0,0⟩, ⟨0,0,0⟩, 7⟩) (r := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) rfl s830 s13 sm ih hf hn

theorem low221 : LowCases b221 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s418 (State.pure _ rfl) sm ih hf hn

theorem low222 : LowCases b222 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s418 (State.pure _ rfl) sm ih hf hn

theorem low223 : LowCases b223 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s418 (State.pure _ rfl) sm ih hf hn

theorem low224 : LowCases b224 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s418 (State.pure _ rfl) sm ih hf hn

theorem low225 : LowCases b225 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s418 (State.pure _ rfl) sm ih hf hn

theorem low226 : LowCases b226 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s418 (State.pure _ rfl) sm ih hf hn

theorem low227 : LowCases b227 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s418 (State.pure _ rfl) sm ih hf hn

theorem low228 : LowCases b228 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) (r := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl s418 s2238 sm ih hf hn

theorem low229 : LowCases b229 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) (r := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl s418 s2239 sm ih hf hn

theorem low230 : LowCases b230 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) (r := ⟨3, 7, ⟨1,0,0⟩, ⟨0,0,0⟩, 8⟩) rfl s418 s1133 sm ih hf hn

theorem low231 : LowCases b231 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) (r := ⟨2, 5, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) rfl s418 s636 sm ih hf hn

theorem low232 : LowCases b232 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) (r := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) rfl s418 s1137 sm ih hf hn

theorem low233 : LowCases b233 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) (r := ⟨3, 5, ⟨1,0,0⟩, ⟨0,0,0⟩, 7⟩) rfl s418 s830 sm ih hf hn

theorem low234 : LowCases b234 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) (r := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) rfl s418 s418 sm ih hf hn

theorem low235 : LowCases b235 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) (r := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) rfl s418 s26 sm ih hf hn

theorem low236 : LowCases b236 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) (r := ⟨3, 4, ⟨1,0,0⟩, ⟨0,0,0⟩, 6⟩) rfl s418 s422 sm ih hf hn

theorem low237 : LowCases b237 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) (r := ⟨3, 4, ⟨0,0,0⟩, ⟨1,0,0⟩, 6⟩) rfl s418 s19 sm ih hf hn

theorem low238 : LowCases b238 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) (r := ⟨2, 4, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) rfl s418 s536 sm ih hf hn

theorem low239 : LowCases b239 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) (r := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) rfl s418 s13 sm ih hf hn

theorem low240 : LowCases b240 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) (r := ⟨1, 2, ⟨1,0,0⟩, ⟨0,0,0⟩, 2⟩) rfl s418 s413 sm ih hf hn

theorem low241 : LowCases b241 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) (r := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) rfl s418 s26 sm ih hf hn

theorem low242 : LowCases b242 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s26 (State.pure _ rfl) sm ih hf hn

theorem low243 : LowCases b243 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s26 (State.pure _ rfl) sm ih hf hn

theorem low244 : LowCases b244 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s26 (State.pure _ rfl) sm ih hf hn

theorem low245 : LowCases b245 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s26 (State.pure _ rfl) sm ih hf hn

theorem low246 : LowCases b246 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s26 (State.pure _ rfl) sm ih hf hn

theorem low247 : LowCases b247 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s26 (State.pure _ rfl) sm ih hf hn

theorem low248 : LowCases b248 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s26 (State.pure _ rfl) sm ih hf hn

theorem low249 : LowCases b249 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) (r := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl s26 s2238 sm ih hf hn

theorem low250 : LowCases b250 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) (r := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl s26 s2239 sm ih hf hn

theorem low251 : LowCases b251 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) (r := ⟨3, 7, ⟨1,0,0⟩, ⟨0,0,0⟩, 8⟩) rfl s26 s1133 sm ih hf hn

theorem low252 : LowCases b252 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) (r := ⟨2, 5, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) rfl s26 s636 sm ih hf hn

theorem low253 : LowCases b253 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) (r := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) rfl s26 s1137 sm ih hf hn

theorem low254 : LowCases b254 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) (r := ⟨3, 5, ⟨1,0,0⟩, ⟨0,0,0⟩, 7⟩) rfl s26 s830 sm ih hf hn

theorem low255 : LowCases b255 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) (r := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) rfl s26 s418 sm ih hf hn

theorem low256 : LowCases b256 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) (r := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) rfl s26 s26 sm ih hf hn

theorem low257 : LowCases b257 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) (r := ⟨3, 4, ⟨1,0,0⟩, ⟨0,0,0⟩, 6⟩) rfl s26 s422 sm ih hf hn

theorem low258 : LowCases b258 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) (r := ⟨3, 4, ⟨0,0,0⟩, ⟨1,0,0⟩, 6⟩) rfl s26 s19 sm ih hf hn

theorem low259 : LowCases b259 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) (r := ⟨2, 4, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) rfl s26 s536 sm ih hf hn

theorem low260 : LowCases b260 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) (r := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) rfl s26 s13 sm ih hf hn

theorem low261 : LowCases b261 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) (r := ⟨1, 2, ⟨1,0,0⟩, ⟨0,0,0⟩, 2⟩) rfl s26 s413 sm ih hf hn

theorem low262 : LowCases b262 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) (r := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) rfl s26 s26 sm ih hf hn

theorem low263 : LowCases b263 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 4, ⟨1,0,0⟩, ⟨0,0,0⟩, 6⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s422 (State.pure _ rfl) sm ih hf hn

theorem low264 : LowCases b264 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 4, ⟨1,0,0⟩, ⟨0,0,0⟩, 6⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s422 (State.pure _ rfl) sm ih hf hn

theorem low265 : LowCases b265 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 4, ⟨1,0,0⟩, ⟨0,0,0⟩, 6⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s422 (State.pure _ rfl) sm ih hf hn

theorem low266 : LowCases b266 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 4, ⟨1,0,0⟩, ⟨0,0,0⟩, 6⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s422 (State.pure _ rfl) sm ih hf hn

theorem low267 : LowCases b267 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 4, ⟨1,0,0⟩, ⟨0,0,0⟩, 6⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s422 (State.pure _ rfl) sm ih hf hn

theorem low268 : LowCases b268 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 4, ⟨1,0,0⟩, ⟨0,0,0⟩, 6⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s422 (State.pure _ rfl) sm ih hf hn

theorem low269 : LowCases b269 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 4, ⟨1,0,0⟩, ⟨0,0,0⟩, 6⟩) (r := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl s422 s2238 sm ih hf hn

theorem low270 : LowCases b270 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 4, ⟨1,0,0⟩, ⟨0,0,0⟩, 6⟩) (r := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl s422 s2239 sm ih hf hn

theorem low271 : LowCases b271 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 4, ⟨1,0,0⟩, ⟨0,0,0⟩, 6⟩) (r := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) rfl s422 s1137 sm ih hf hn

theorem low272 : LowCases b272 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 4, ⟨1,0,0⟩, ⟨0,0,0⟩, 6⟩) (r := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) rfl s422 s418 sm ih hf hn

theorem low273 : LowCases b273 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 4, ⟨1,0,0⟩, ⟨0,0,0⟩, 6⟩) (r := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) rfl s422 s26 sm ih hf hn

theorem low274 : LowCases b274 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 4, ⟨1,0,0⟩, ⟨0,0,0⟩, 6⟩) (r := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) rfl s422 s13 sm ih hf hn

theorem low275 : LowCases b275 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 4, ⟨0,0,0⟩, ⟨1,0,0⟩, 6⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s19 (State.pure _ rfl) sm ih hf hn

theorem low276 : LowCases b276 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 4, ⟨0,0,0⟩, ⟨1,0,0⟩, 6⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s19 (State.pure _ rfl) sm ih hf hn

theorem low277 : LowCases b277 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 4, ⟨0,0,0⟩, ⟨1,0,0⟩, 6⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s19 (State.pure _ rfl) sm ih hf hn

theorem low278 : LowCases b278 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 4, ⟨0,0,0⟩, ⟨1,0,0⟩, 6⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s19 (State.pure _ rfl) sm ih hf hn

theorem low279 : LowCases b279 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 4, ⟨0,0,0⟩, ⟨1,0,0⟩, 6⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s19 (State.pure _ rfl) sm ih hf hn

theorem low280 : LowCases b280 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 4, ⟨0,0,0⟩, ⟨1,0,0⟩, 6⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s19 (State.pure _ rfl) sm ih hf hn

theorem low281 : LowCases b281 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 4, ⟨0,0,0⟩, ⟨1,0,0⟩, 6⟩) (r := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl s19 s2238 sm ih hf hn

theorem low282 : LowCases b282 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 4, ⟨0,0,0⟩, ⟨1,0,0⟩, 6⟩) (r := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl s19 s2239 sm ih hf hn

theorem low283 : LowCases b283 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 4, ⟨0,0,0⟩, ⟨1,0,0⟩, 6⟩) (r := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) rfl s19 s1137 sm ih hf hn

theorem low284 : LowCases b284 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 4, ⟨0,0,0⟩, ⟨1,0,0⟩, 6⟩) (r := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) rfl s19 s418 sm ih hf hn

theorem low285 : LowCases b285 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 4, ⟨0,0,0⟩, ⟨1,0,0⟩, 6⟩) (r := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) rfl s19 s26 sm ih hf hn

theorem low286 : LowCases b286 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨3, 4, ⟨0,0,0⟩, ⟨1,0,0⟩, 6⟩) (r := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) rfl s19 s13 sm ih hf hn

theorem low287 : LowCases b287 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 4, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s536 (State.pure _ rfl) sm ih hf hn

theorem low288 : LowCases b288 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 4, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s536 (State.pure _ rfl) sm ih hf hn

theorem low289 : LowCases b289 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 4, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s536 (State.pure _ rfl) sm ih hf hn

theorem low290 : LowCases b290 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 4, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s536 (State.pure _ rfl) sm ih hf hn

theorem low291 : LowCases b291 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 4, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s536 (State.pure _ rfl) sm ih hf hn

theorem low292 : LowCases b292 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 4, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s536 (State.pure _ rfl) sm ih hf hn

theorem low293 : LowCases b293 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 4, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) (r := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl s536 s2238 sm ih hf hn

theorem low294 : LowCases b294 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 4, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) (r := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl s536 s2239 sm ih hf hn

theorem low295 : LowCases b295 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 4, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) (r := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) rfl s536 s1137 sm ih hf hn

theorem low296 : LowCases b296 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 4, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) (r := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) rfl s536 s418 sm ih hf hn

theorem low297 : LowCases b297 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 4, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) (r := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) rfl s536 s26 sm ih hf hn

theorem low298 : LowCases b298 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 4, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) (r := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) rfl s536 s13 sm ih hf hn

theorem low299 : LowCases b299 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s13 (State.pure _ rfl) sm ih hf hn

theorem low300 : LowCases b300 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s13 (State.pure _ rfl) sm ih hf hn

theorem low301 : LowCases b301 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s13 (State.pure _ rfl) sm ih hf hn

theorem low302 : LowCases b302 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s13 (State.pure _ rfl) sm ih hf hn

theorem low303 : LowCases b303 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s13 (State.pure _ rfl) sm ih hf hn

theorem low304 : LowCases b304 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s13 (State.pure _ rfl) sm ih hf hn

theorem low305 : LowCases b305 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s13 (State.pure _ rfl) sm ih hf hn

theorem low306 : LowCases b306 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) (r := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl s13 s2238 sm ih hf hn

theorem low307 : LowCases b307 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) (r := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl s13 s2239 sm ih hf hn

theorem low308 : LowCases b308 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) (r := ⟨3, 7, ⟨1,0,0⟩, ⟨0,0,0⟩, 8⟩) rfl s13 s1133 sm ih hf hn

theorem low309 : LowCases b309 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) (r := ⟨2, 5, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) rfl s13 s636 sm ih hf hn

theorem low310 : LowCases b310 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) (r := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) rfl s13 s1137 sm ih hf hn

theorem low311 : LowCases b311 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) (r := ⟨3, 5, ⟨1,0,0⟩, ⟨0,0,0⟩, 7⟩) rfl s13 s830 sm ih hf hn

theorem low312 : LowCases b312 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) (r := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) rfl s13 s418 sm ih hf hn

theorem low313 : LowCases b313 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) (r := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) rfl s13 s26 sm ih hf hn

theorem low314 : LowCases b314 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) (r := ⟨3, 4, ⟨1,0,0⟩, ⟨0,0,0⟩, 6⟩) rfl s13 s422 sm ih hf hn

theorem low315 : LowCases b315 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) (r := ⟨3, 4, ⟨0,0,0⟩, ⟨1,0,0⟩, 6⟩) rfl s13 s19 sm ih hf hn

theorem low316 : LowCases b316 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) (r := ⟨2, 4, ⟨0,0,0⟩, ⟨0,0,0⟩, 5⟩) rfl s13 s536 sm ih hf hn

theorem low317 : LowCases b317 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) (r := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) rfl s13 s13 sm ih hf hn

theorem low318 : LowCases b318 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) (r := ⟨1, 2, ⟨1,0,0⟩, ⟨0,0,0⟩, 2⟩) rfl s13 s413 sm ih hf hn

theorem low319 : LowCases b319 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) (r := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) rfl s13 s26 sm ih hf hn

theorem low320 : LowCases b320 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨1, 2, ⟨1,0,0⟩, ⟨0,0,0⟩, 2⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s413 (State.pure _ rfl) sm ih hf hn

theorem low321 : LowCases b321 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨1, 2, ⟨1,0,0⟩, ⟨0,0,0⟩, 2⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s413 (State.pure _ rfl) sm ih hf hn

theorem low322 : LowCases b322 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨1, 2, ⟨1,0,0⟩, ⟨0,0,0⟩, 2⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s413 (State.pure _ rfl) sm ih hf hn

theorem low323 : LowCases b323 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨1, 2, ⟨1,0,0⟩, ⟨0,0,0⟩, 2⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s413 (State.pure _ rfl) sm ih hf hn

theorem low324 : LowCases b324 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨1, 2, ⟨1,0,0⟩, ⟨0,0,0⟩, 2⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s413 (State.pure _ rfl) sm ih hf hn

theorem low325 : LowCases b325 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨1, 2, ⟨1,0,0⟩, ⟨0,0,0⟩, 2⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s413 (State.pure _ rfl) sm ih hf hn

theorem low326 : LowCases b326 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨1, 2, ⟨1,0,0⟩, ⟨0,0,0⟩, 2⟩) (r := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl s413 s2238 sm ih hf hn

theorem low327 : LowCases b327 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨1, 2, ⟨1,0,0⟩, ⟨0,0,0⟩, 2⟩) (r := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl s413 s2239 sm ih hf hn

theorem low328 : LowCases b328 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨1, 2, ⟨1,0,0⟩, ⟨0,0,0⟩, 2⟩) (r := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) rfl s413 s1137 sm ih hf hn

theorem low329 : LowCases b329 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨1, 2, ⟨1,0,0⟩, ⟨0,0,0⟩, 2⟩) (r := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) rfl s413 s418 sm ih hf hn

theorem low330 : LowCases b330 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨1, 2, ⟨1,0,0⟩, ⟨0,0,0⟩, 2⟩) (r := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) rfl s413 s26 sm ih hf hn

theorem low331 : LowCases b331 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨1, 2, ⟨1,0,0⟩, ⟨0,0,0⟩, 2⟩) (r := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) rfl s413 s13 sm ih hf hn

theorem low332 : LowCases b332 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s26 (State.pure _ rfl) sm ih hf hn

theorem low333 : LowCases b333 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s26 (State.pure _ rfl) sm ih hf hn

theorem low334 : LowCases b334 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s26 (State.pure _ rfl) sm ih hf hn

theorem low335 : LowCases b335 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s26 (State.pure _ rfl) sm ih hf hn

theorem low336 : LowCases b336 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s26 (State.pure _ rfl) sm ih hf hn

theorem low337 : LowCases b337 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) (r := ⟨0, 0, ⟨0,0,0⟩, ⟨0,0,0⟩, 0⟩) rfl s26 (State.pure _ rfl) sm ih hf hn

theorem low338 : LowCases b338 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) (r := ⟨4, 8, ⟨0,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl s26 s2238 sm ih hf hn

theorem low339 : LowCases b339 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) (r := ⟨4, 8, ⟨1,0,0⟩, ⟨0,0,0⟩, 10⟩) rfl s26 s2239 sm ih hf hn

theorem low340 : LowCases b340 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) (r := ⟨4, 6, ⟨0,0,0⟩, ⟨0,0,0⟩, 9⟩) rfl s26 s1137 sm ih hf hn

theorem low341 : LowCases b341 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) (r := ⟨2, 3, ⟨1,0,0⟩, ⟨0,0,0⟩, 4⟩) rfl s26 s418 sm ih hf hn

theorem low342 : LowCases b342 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) (r := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) rfl s26 s26 sm ih hf hn

theorem low343 : LowCases b343 :=
  fun _ _ hf hn sm ih =>
    lowBound (l := ⟨4, 5, ⟨0,0,0⟩, ⟨1,0,0⟩, 8⟩) (r := ⟨2, 3, ⟨0,0,0⟩, ⟨1,0,0⟩, 4⟩) rfl s26 s13 sm ih hf hn

theorem allLow : ∀ f, Listed f → LowCases f :=
  fun _ h => Listed.rec (motive := fun f _ => LowCases f)
    low0 low1 low2 low3 low4 low5 low6 low7
    low8 low9 low10 low11 low12 low13 low14 low15
    low16 low17 low18 low19 low20 low21 low22 low23
    low24 low25 low26 low27 low28 low29 low30 low31
    low32 low33 low34 low35 low36 low37 low38 low39
    low40 low41 low42 low43 low44 low45 low46 low47
    low48 low49 low50 low51 low52 low53 low54 low55
    low56 low57 low58 low59 low60 low61 low62 low63
    low64 low65 low66 low67 low68 low69 low70 low71
    low72 low73 low74 low75 low76 low77 low78 low79
    low80 low81 low82 low83 low84 low85 low86 low87
    low88 low89 low90 low91 low92 low93 low94 low95
    low96 low97 low98 low99 low100 low101 low102 low103
    low104 low105 low106 low107 low108 low109 low110 low111
    low112 low113 low114 low115 low116 low117 low118 low119
    low120 low121 low122 low123 low124 low125 low126 low127
    low128 low129 low130 low131 low132 low133 low134 low135
    low136 low137 low138 low139 low140 low141 low142 low143
    low144 low145 low146 low147 low148 low149 low150 low151
    low152 low153 low154 low155 low156 low157 low158 low159
    low160 low161 low162 low163 low164 low165 low166 low167
    low168 low169 low170 low171 low172 low173 low174 low175
    low176 low177 low178 low179 low180 low181 low182 low183
    low184 low185 low186 low187 low188 low189 low190 low191
    low192 low193 low194 low195 low196 low197 low198 low199
    low200 low201 low202 low203 low204 low205 low206 low207
    low208 low209 low210 low211 low212 low213 low214 low215
    low216 low217 low218 low219 low220 low221 low222 low223
    low224 low225 low226 low227 low228 low229 low230 low231
    low232 low233 low234 low235 low236 low237 low238 low239
    low240 low241 low242 low243 low244 low245 low246 low247
    low248 low249 low250 low251 low252 low253 low254 low255
    low256 low257 low258 low259 low260 low261 low262 low263
    low264 low265 low266 low267 low268 low269 low270 low271
    low272 low273 low274 low275 low276 low277 low278 low279
    low280 low281 low282 low283 low284 low285 low286 low287
    low288 low289 low290 low291 low292 low293 low294 low295
    low296 low297 low298 low299 low300 low301 low302 low303
    low304 low305 low306 low307 low308 low309 low310 low311
    low312 low313 low314 low315 low316 low317 low318 low319
    low320 low321 low322 low323 low324 low325 low326 low327
    low328 low329 low330 low331 low332 low333 low334 low335
    low336 low337 low338 low339 low340 low341 low342 low343
    h

end TapeMerge.Tables
