import Dedekind.Regen
import Dedekind.Data.M10mod64

/-! Generated file. Counts of the mod 64 proof, for smaller sets of generators. -/

namespace Dedekind.M10mod128

open M10mod64

def u0 : Gens × ℕ := ([s0.1.getD 0 ([], false), s0.1.getD 1 ([], false), s0.1.getD 3 ([], false)], s0.2)
theorem u0_ok : Nat.card {f : D 10 // ∀ g ∈ u0.1, gEl 10 g • f = f} ≡ u0.2 [MOD 256] := by
  rw [card_regen (ls := [[0], [1], [0, 1, 0], [2]]) (G := s0.1) (by decide +kernel) rfl]; exact s0_ok

def u1 : Gens × ℕ := ([s1.1.getD 0 ([], false), s1.1.getD 1 ([], false), s1.1.getD 3 ([], false)], s1.2)
theorem u1_ok : Nat.card {f : D 10 // ∀ g ∈ u1.1, gEl 10 g • f = f} ≡ u1.2 [MOD modV] := by
  rw [card_regen (ls := [[0], [1], [2, 1, 2], [2], [1, 2, 1]]) (G := s1.1) (by decide +kernel) rfl]; exact s1_ok

def u2 : Gens × ℕ := ([s3.1.getD 0 ([], false), s3.1.getD 1 ([], false), s3.1.getD 3 ([], false)], s3.2)
theorem u2_ok : Nat.card {f : D 10 // ∀ g ∈ u2.1, gEl 10 g • f = f} ≡ u2.2 [MOD 256] := by
  rw [card_regen (ls := [[0], [1], [0, 1, 0], [2]]) (G := s3.1) (by decide +kernel) rfl]; exact s3_ok

def u3 : Gens × ℕ := ([s4.1.getD 0 ([], false), s4.1.getD 1 ([], false), s4.1.getD 3 ([], false)], s4.2)
theorem u3_ok : Nat.card {f : D 10 // ∀ g ∈ u3.1, gEl 10 g • f = f} ≡ u3.2 [MOD 256] := by
  rw [card_regen (ls := [[0], [1], [0, 1, 0], [2]]) (G := s4.1) (by decide +kernel) rfl]; exact s4_ok

def u4 : Gens × ℕ := ([s6.1.getD 0 ([], false), s6.1.getD 1 ([], false), s6.1.getD 3 ([], false)], s6.2)
theorem u4_ok : Nat.card {f : D 10 // ∀ g ∈ u4.1, gEl 10 g • f = f} ≡ u4.2 [MOD 256] := by
  rw [card_regen (ls := [[0], [1], [0, 1, 0], [2]]) (G := s6.1) (by decide +kernel) rfl]; exact s6_ok

def u5 : Gens × ℕ := ([s8.1.getD 0 ([], false), s8.1.getD 2 ([], false), s8.1.getD 3 ([], false)], s8.2)
theorem u5_ok : Nat.card {f : D 10 // ∀ g ∈ u5.1, gEl 10 g • f = f} ≡ u5.2 [MOD modV] := by
  rw [card_regen (ls := [[0], [1, 0, 1], [1], [2], [0, 1, 0], [0, 2, 0]]) (G := s8.1) (by decide +kernel) rfl]; exact s8_ok

def u6 : Gens × ℕ := ([s13.1.getD 0 ([], false), s13.1.getD 1 ([], false), s13.1.getD 3 ([], false)], s13.2)
theorem u6_ok : Nat.card {f : D 10 // ∀ g ∈ u6.1, gEl 10 g • f = f} ≡ u6.2 [MOD modV] := by
  rw [card_regen (ls := [[0], [1], [2, 1, 2], [2], [1, 2, 1]]) (G := s13.1) (by decide +kernel) rfl]; exact s13_ok

def u7 : Gens × ℕ := ([s16.1.getD 0 ([], false), s16.1.getD 1 ([], false), s16.1.getD 3 ([], false)], s16.2)
theorem u7_ok : Nat.card {f : D 10 // ∀ g ∈ u7.1, gEl 10 g • f = f} ≡ u7.2 [MOD 256] := by
  rw [card_regen (ls := [[0], [1], [0, 1, 0], [2]]) (G := s16.1) (by decide +kernel) rfl]; exact s16_ok

def u8 : Gens × ℕ := ([s18.1.getD 0 ([], false), s18.1.getD 1 ([], false), s18.1.getD 3 ([], false)], s18.2)
theorem u8_ok : Nat.card {f : D 10 // ∀ g ∈ u8.1, gEl 10 g • f = f} ≡ u8.2 [MOD modV] := by
  rw [card_regen (ls := [[0], [1], [2, 1, 2], [2], [1, 2, 1]]) (G := s18.1) (by decide +kernel) rfl]; exact s18_ok

def u9 : Gens × ℕ := ([s37.1.getD 0 ([], false), s37.1.getD 1 ([], false), s37.1.getD 3 ([], false)], s37.2)
theorem u9_ok : Nat.card {f : D 10 // ∀ g ∈ u9.1, gEl 10 g • f = f} ≡ u9.2 [MOD 256] := by
  rw [card_regen (ls := [[0], [1], [0, 1, 0], [2]]) (G := s37.1) (by decide +kernel) rfl]; exact s37_ok

def u10 : Gens × ℕ := ([s38.1.getD 0 ([], false), s38.1.getD 1 ([], false), s38.1.getD 3 ([], false)], s38.2)
theorem u10_ok : Nat.card {f : D 10 // ∀ g ∈ u10.1, gEl 10 g • f = f} ≡ u10.2 [MOD 256] := by
  rw [card_regen (ls := [[0], [1], [0, 1, 0], [2]]) (G := s38.1) (by decide +kernel) rfl]; exact s38_ok

def u11 : Gens × ℕ := ([s61.1.getD 0 ([], false), s61.1.getD 2 ([], false), s61.1.getD 3 ([], false)], s61.2)
theorem u11_ok : Nat.card {f : D 10 // ∀ g ∈ u11.1, gEl 10 g • f = f} ≡ u11.2 [MOD modV] := by
  rw [card_regen (ls := [[0], [1, 0, 1], [1], [2], [0, 1, 0], [0, 2, 0]]) (G := s61.1) (by decide +kernel) rfl]; exact s61_ok

def u12 : Gens × ℕ := ([s68.1.getD 0 ([], false), s68.1.getD 1 ([], false), s68.1.getD 2 ([], false), s68.1.getD 3 ([], false)], s68.2)
theorem u12_ok : Nat.card {f : D 10 // ∀ g ∈ u12.1, gEl 10 g • f = f} ≡ u12.2 [MOD modV] := by
  rw [card_regen (ls := [[0], [1], [2], [3], [1, 2, 3]]) (G := s68.1) (by decide +kernel) rfl]; exact s68_ok

def u13 : Gens × ℕ := ([s70.1.getD 0 ([], false), s70.1.getD 1 ([], false), s70.1.getD 3 ([], false)], s70.2)
theorem u13_ok : Nat.card {f : D 10 // ∀ g ∈ u13.1, gEl 10 g • f = f} ≡ u13.2 [MOD modV] := by
  rw [card_regen (ls := [[0], [1], [2, 1, 2], [2], [1, 2, 1]]) (G := s70.1) (by decide +kernel) rfl]; exact s70_ok

def u14 : Gens × ℕ := ([s73.1.getD 0 ([], false), s73.1.getD 1 ([], false), s73.1.getD 3 ([], false)], s73.2)
theorem u14_ok : Nat.card {f : D 10 // ∀ g ∈ u14.1, gEl 10 g • f = f} ≡ u14.2 [MOD modV] := by
  rw [card_regen (ls := [[0], [1], [2, 1, 2], [2], [1, 2, 1]]) (G := s73.1) (by decide +kernel) rfl]; exact s73_ok

def u15 : Gens × ℕ := ([s75.1.getD 0 ([], false), s75.1.getD 1 ([], false), s75.1.getD 2 ([], false), s75.1.getD 3 ([], false)], s75.2)
theorem u15_ok : Nat.card {f : D 10 // ∀ g ∈ u15.1, gEl 10 g • f = f} ≡ u15.2 [MOD modV] := by
  rw [card_regen (ls := [[0], [1], [2], [3], [1, 2, 3], [0, 2, 3]]) (G := s75.1) (by decide +kernel) rfl]; exact s75_ok

def u16 : Gens × ℕ := ([s79.1.getD 0 ([], false), s79.1.getD 1 ([], false), s79.1.getD 3 ([], false)], s79.2)
theorem u16_ok : Nat.card {f : D 10 // ∀ g ∈ u16.1, gEl 10 g • f = f} ≡ u16.2 [MOD modV] := by
  rw [card_regen (ls := [[0], [1], [2, 1, 2], [2], [1, 2, 1]]) (G := s79.1) (by decide +kernel) rfl]; exact s79_ok

def u17 : Gens × ℕ := ([s85.1.getD 0 ([], false), s85.1.getD 1 ([], false), s85.1.getD 3 ([], false)], s85.2)
theorem u17_ok : Nat.card {f : D 10 // ∀ g ∈ u17.1, gEl 10 g • f = f} ≡ u17.2 [MOD modV] := by
  rw [card_regen (ls := [[0], [1], [2, 1, 2], [2], [1, 2, 1]]) (G := s85.1) (by decide +kernel) rfl]; exact s85_ok

def u18 : Gens × ℕ := ([s86.1.getD 0 ([], false), s86.1.getD 1 ([], false), s86.1.getD 3 ([], false)], s86.2)
theorem u18_ok : Nat.card {f : D 10 // ∀ g ∈ u18.1, gEl 10 g • f = f} ≡ u18.2 [MOD modV] := by
  rw [card_regen (ls := [[0], [1], [2, 1, 2], [2], [1, 2, 1]]) (G := s86.1) (by decide +kernel) rfl]; exact s86_ok

def u19 : Gens × ℕ := ([s118.1.getD 0 ([], false), s118.1.getD 2 ([], false), s118.1.getD 3 ([], false)], s118.2)
theorem u19_ok : Nat.card {f : D 10 // ∀ g ∈ u19.1, gEl 10 g • f = f} ≡ u19.2 [MOD modV] := by
  rw [card_regen (ls := [[0], [1, 0, 1], [1], [2], [0, 1, 0], [0, 2, 0]]) (G := s118.1) (by decide +kernel) rfl]; exact s118_ok

def u20 : Gens × ℕ := ([s136.1.getD 0 ([], false), s136.1.getD 1 ([], false), s136.1.getD 3 ([], false), s136.1.getD 4 ([], false)], s136.2)
theorem u20_ok : Nat.card {f : D 10 // ∀ g ∈ u20.1, gEl 10 g • f = f} ≡ u20.2 [MOD modV] := by
  rw [card_regen (ls := [[0], [1], [0, 1], [2], [3], [2, 3]]) (G := s136.1) (by decide +kernel) rfl]; exact s136_ok

def u21 : Gens × ℕ := ([s145.1.getD 0 ([], false), s145.1.getD 1 ([], false), s145.1.getD 3 ([], false), s145.1.getD 4 ([], false)], s145.2)
theorem u21_ok : Nat.card {f : D 10 // ∀ g ∈ u21.1, gEl 10 g • f = f} ≡ u21.2 [MOD modV] := by
  rw [card_regen (ls := [[0], [1], [0, 1], [2], [3], [2, 3]]) (G := s145.1) (by decide +kernel) rfl]; exact s145_ok

def u22 : Gens × ℕ := ([s184.1.getD 0 ([], false), s184.1.getD 2 ([], false), s184.1.getD 4 ([], false)], s184.2)
theorem u22_ok : Nat.card {f : D 10 // ∀ g ∈ u22.1, gEl 10 g • f = f} ≡ u22.2 [MOD modV] := by
  rw [card_regen (ls := [[0], [1, 0, 1], [1], [0, 1, 0], [2], [0, 2, 0]]) (G := s184.1) (by decide +kernel) rfl]; exact s184_ok

def u23 : Gens × ℕ := ([s248.1.getD 0 ([], false), s248.1.getD 2 ([], false), s248.1.getD 3 ([], false)], s248.2)
theorem u23_ok : Nat.card {f : D 10 // ∀ g ∈ u23.1, gEl 10 g • f = f} ≡ u23.2 [MOD modV] := by
  rw [card_regen (ls := [[0], [0, 0, 0], [1], [2], [0, 0, 1], [0, 0, 2]]) (G := s248.1) (by decide +kernel) rfl]; exact s248_ok

def u24 : Gens × ℕ := ([s294.1.getD 0 ([], false), s294.1.getD 1 ([], false), s294.1.getD 2 ([], false), s294.1.getD 3 ([], false)], s294.2)
theorem u24_ok : Nat.card {f : D 10 // ∀ g ∈ u24.1, gEl 10 g • f = f} ≡ u24.2 [MOD modV] := by
  rw [card_regen (ls := [[0], [1], [2], [3], [0, 1, 2, 3]]) (G := s294.1) (by decide +kernel) rfl]; exact s294_ok

def u25 : Gens × ℕ := ([s373.1.getD 0 ([], false), s373.1.getD 1 ([], false), s373.1.getD 3 ([], false)], s373.2)
theorem u25_ok : Nat.card {f : D 10 // ∀ g ∈ u25.1, gEl 10 g • f = f} ≡ u25.2 [MOD modV] := by
  rw [card_regen (ls := [[0], [1], [1, 1, 1], [2], [1, 1, 2]]) (G := s373.1) (by decide +kernel) rfl]; exact s373_ok

def u26 : Gens × ℕ := ([s446.1.getD 0 ([], false), s446.1.getD 4 ([], false)], s446.2)
theorem u26_ok : Nat.card {f : D 10 // ∀ g ∈ u26.1, gEl 10 g • f = f} ≡ u26.2 [MOD modV] := by
  rw [card_regen (ls := [[0], [1, 0, 1], [1, 1, 0], [0, 1, 1], [1], [0, 1, 0, 1, 1], [0, 1, 0], [0, 1, 1, 0, 1]]) (G := s446.1) (by decide +kernel) rfl]; exact s446_ok

def u27 : Gens × ℕ := ([s455.1.getD 0 ([], false), s455.1.getD 2 ([], false), s455.1.getD 4 ([], false)], s455.2)
theorem u27_ok : Nat.card {f : D 10 // ∀ g ∈ u27.1, gEl 10 g • f = f} ≡ u27.2 [MOD modV] := by
  rw [card_regen (ls := [[0], [0, 1, 2, 1, 2], [1], [2, 1, 2], [2], [1, 2, 1]]) (G := s455.1) (by decide +kernel) rfl]; exact s455_ok

end Dedekind.M10mod128
