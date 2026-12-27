import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import FiniteFreeCurves.Convolution.Permutation
import FiniteFreeCurves.Score.RootMap
import FiniteFreeCurves.Outlook.Stability

/-! # Sharp stability for finite free additive convolution -/

/-! ## SharpDefs -/
section
/-! Real arrays and the quantities in the sharp stability bound. -/

open Finset
noncomputable section
namespace HHS
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ

variable {n : ℕ}

def dot (x y : Vec n) : ℝ := ∑ i, x i * y i
def sq (x : Vec n) : ℝ := ∑ i, x i ^ 2
def msq (Z : Mat n) : ℝ := ∑ i, ∑ j, (Z i j) ^ 2
def innerM (H Z : Mat n) : ℝ := ∑ i, ∑ j, H i j * Z i j
def Centered (x : Vec n) : Prop := ∑ i, x i = 0
def Bal (Z : Mat n) : Prop :=
  (∀ i, ∑ j, Z i j = 0) ∧ (∀ j, ∑ i, Z i j = 0)
def leftVec (a : Vec n) (Z : Mat n) : Vec n := fun j ↦ ∑ i, a i * Z i j
def rightVec (b : Vec n) (Z : Mat n) : Vec n := fun i ↦ ∑ j, b j * Z i j
def leftM (a : Vec n) (Z : Mat n) : Mat n := fun i j ↦ a i * Z i j
def rightM (b : Vec n) (Z : Mat n) : Mat n := fun i j ↦ b j * Z i j

def wedge (a b u v : Vec n) : Mat n := fun i j ↦ a i * v j - u i * b j
def dd (H : Mat n) (i k j l : Fin n) : ℝ :=
  H i j - H k j - H i l + H k l

def projGap (a b : Vec n) (Z : Mat n) : Mat n :=
  fun i j ↦ (b j - a i) * Z i j - rightVec b Z i / n + leftVec a Z j / n

def cost (a b : Vec n) (Z : Mat n) : ℝ :=
  ((n:ℝ) * (n-1) / (2 * (n-2))) * msq (projGap a b Z)
    + (1 - 1 / (n:ℝ)) * (sq a + sq b) * msq Z - msq (leftM a Z) - msq (rightM b Z)

def K : ℝ := (2 + Real.sqrt 3) / 4
def factor (n : ℕ) (A B : ℝ) : ℝ := (n:ℝ) * K * (A+B)^2 / (2*A*B)
def sharp (n : ℕ) : ℝ := (4 - 2 * Real.sqrt 3) / n

end HHS
end
end

/-! ## SharpPoly -/
section
/-!
# Ordinary deletion polynomials
All degrees, without simplicity or positivity hypotheses. An element of the
dual can act on the raw polynomials, with no truncated-series convention.
-/
noncomputable section
open Finset Polynomial FiniteFree
namespace HHS

abbrev Obs := ℝ[X] →ₗ[ℝ] ℝ
variable {n : ℕ}
def omitRoot (a : Vec n) (i : Fin n) : ℝ[X] :=
  ∏ k ∈ univ.erase i, (X - C (a k))
def full (a b : Vec n) : ℝ[X] := rootPoly a ⊞[n] rootPoly b
def minorP (a b : Vec n) (i j : Fin n) : ℝ[X] :=
  omitRoot a i ⊞[n-1] omitRoot b j
def markP (a b : Vec n) (i j : Fin n) : ℝ[X] :=
  (X - C (a i + b j)) * minorP a b i j
def slopeP (a b : Vec n) (i : Fin n) : ℝ[X] :=
  omitRoot a i ⊞[n] rootPoly b

def φev (x : ℝ) : Obs := (aeval x : ℝ[X] →ₐ[ℝ] ℝ).toLinearMap
@[simp] theorem φev_eq (x : ℝ) (p : ℝ[X]) : φev x p = p.eval x := rfl

def obsOut (a b : Vec n) (φ : Obs) : Vec n :=
  fun i ↦ φ (omitRoot (rootMap a b) i)
def obsSlope (a b : Vec n) (φ : Obs) : Vec n :=
  fun i ↦ φ (slopeP a b i)
def obsH (a b : Vec n) (φ : Obs) : Mat n :=
  fun i j ↦ φ (minorP a b i j)
def obsC (a b : Vec n) (φ : Obs) : Mat n :=
  fun i j ↦ φ (markP a b i j)
def obsW (a b : Vec n) (φ : Obs) : Mat n :=
  fun i j ↦ (a i - b j) * obsH a b φ i j

lemma factor_at (a : Vec n) (i : Fin n) :
    (X - C (a i)) * omitRoot a i = rootPoly a := by
  exact mul_prod_erase _ (fun k ↦ X - C (a k)) (mem_univ i)

lemma omit_succ (a : Vec (n+1)) (i : Fin (n+1)) :
    omitRoot a i = rootPoly (a ∘ i.succAbove) := by
  apply mul_left_cancel₀ (X_sub_C_ne_zero (a i))
  rw [factor_at, ← rootPoly_eq_X_sub_C_mul]

lemma nat_omit (a : Vec (n+1)) (i : Fin (n+1)) :
    (omitRoot a i).natDegree ≤ n := by
  rw [omit_succ, natDegree_rootPoly]

lemma sum_omit (a : Vec n) : ∑ i, omitRoot a i = derivative (rootPoly a) :=
  (derivative_rootPoly a).symm

lemma full_eq (a b : Vec n) : rootPoly (rootMap a b) = full a b := rootPoly_rootMap a b

lemma full_swap (a b : Vec n) : full b a = full a b := conv_comm _ _
lemma minor_swap (a b : Vec n) (i j : Fin n) :
    minorP b a j i = minorP a b i j := conv_comm _ _
lemma mark_swap (a b : Vec n) (i j : Fin n) :
    markP b a j i = markP a b i j := by
  rw [markP, markP, minor_swap, add_comm]

lemma sum_slope (a b : Vec n) :
    ∑ i, slopeP a b i = derivative (full a b) := by
  unfold slopeP full
  rw [← sum_conv, sum_omit, derivative_conv_left (natDegree_rootPoly _).le]

lemma sum_obsOut (a b : Vec n) (φ : Obs) :
    ∑ i, obsOut a b φ i = φ (derivative (full a b)) := by
  unfold obsOut
  rw [← map_sum, sum_omit, full_eq]

lemma sum_obsSlope (a b : Vec n) (φ : Obs) :
    ∑ i, obsSlope a b φ i = φ (derivative (full a b)) := by
  unfold obsSlope
  rw [← map_sum, sum_slope]

lemma sum_minor (a b : Vec n) (i : Fin n) :
    ∑ j, minorP a b i j = (n : ℝ) • slopeP a b i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    unfold minorP slopeP
    rw [Nat.succ_sub_one, ← conv_sum, sum_omit, conv_succ (nat_omit _ _),
      normDeriv, conv_smul_right, smul_smul]
    push_cast
    rw [mul_inv_cancel₀ hn, one_smul]

lemma sum_mark (a b : Vec n) (i : Fin n) :
    ∑ j, markP a b i j = (n : ℝ) • full a b := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    have h := X_sub_C_mul_conv_rootPoly (a i) (nat_omit a i) b
    rw [factor_at] at h
    rw [full, h, smul_smul]
    push_cast
    rw [mul_inv_cancel₀ hn, one_smul]
    rfl

lemma sum_obsH (a b : Vec n) (φ : Obs) (i : Fin n) :
    ∑ j, obsH a b φ i j = (n:ℝ) * obsSlope a b φ i := by
  unfold obsH obsSlope
  rw [← map_sum, sum_minor, map_smul, smul_eq_mul]

lemma sum_obsH_col (a b : Vec n) (φ : Obs) (j : Fin n) :
    ∑ i, obsH a b φ i j = (n:ℝ) * obsSlope b a φ j := by
  simpa only [obsH, minor_swap a b] using sum_obsH b a φ j

lemma sum_obsC (a b : Vec n) (φ : Obs) (i : Fin n) :
    ∑ j, obsC a b φ i j = (n:ℝ) * φ (full a b) := by
  unfold obsC
  rw [← map_sum, sum_mark, map_smul, smul_eq_mul]

lemma sum_obsC_col (a b : Vec n) (φ : Obs) (j : Fin n) :
    ∑ i, obsC a b φ i j = (n:ℝ) * φ (full a b) := by
  simpa only [obsC, mark_swap a b, full_swap a b] using sum_obsC b a φ j

lemma eval_obsC (a b : Vec n) (x : ℝ) (i j : Fin n) :
    obsC a b (φev x) i j = (x - (a i + b j)) * obsH a b (φev x) i j := by
  simp [obsC, obsH, markP]

end HHS
end
end

/-! ## SharpInsert -/
section
noncomputable section
open Finset Polynomial FiniteFree
namespace HHS

variable {n : ℕ}

/-- Insert a new factor, differentiate, and keep the individual omitted terms. -/
lemma insert_deriv (a : Vec n) (w : ℝ) :
    derivative ((X - C w) * rootPoly a) =
      ((n:ℝ)+1) • rootPoly a + ∑ i, (a i-w) • omitRoot a i := by
  have hi (i : Fin n) :
      (X - C w) * omitRoot a i = rootPoly a + (a i-w) • omitRoot a i := by
    rw [← factor_at a i, smul_eq_C_mul, map_sub]
    ring
  rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
    ← sum_omit, mul_sum]
  simp only [hi, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, add_smul,
    one_smul, Nat.cast_smul_eq_nsmul]
  abel

/-- Ordinary, unshifted first moment. -/
lemma obs_euler (a b : Vec n) (x : ℝ) :
    dot a (obsSlope a b (φev x)) + dot b (obsSlope b a (φev x)) =
      x * φev x (derivative (full a b)) - n * φev x (full a b) := by
  cases n with
  | zero =>
    have ha : φev x (derivative (full a b)) = 0 := by rw [← sum_obsSlope]; simp
    simp [dot, ha]
  | succ m =>
    let H := obsH a b (φev x)
    let F := φev x (full a b)
    let D := φev x (derivative (full a b))
    let N : ℝ := ((m+1:ℕ):ℝ)
    have hn : N ≠ 0 := by unfold N; positivity
    have c : ∑ i, ∑ j, obsC a b (φev x) i j = N * (N * F) := by
      simp only [sum_obsC, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
    have sH : ∑ i, ∑ j, H i j = N * D := by
      simp only [H, sum_obsH, ← mul_sum, sum_obsSlope]; rfl
    have sa : (∑ i, ∑ j, a i * H i j) = N * dot a (obsSlope a b (φev x)) := by
      unfold dot
      simp only [H, ← mul_sum, sum_obsH]
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      unfold N
      ring
    have sb : (∑ i, ∑ j, b j * H i j) = N * dot b (obsSlope b a (φev x)) := by
      rw [sum_comm]
      unfold dot
      simp only [H, ← mul_sum, sum_obsH_col]
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      unfold N
      ring
    have E (i j : Fin (m+1)) :
        obsC a b (φev x) i j = x * H i j - a i * H i j - b j * H i j := by
      rw [eval_obsC]
      unfold H
      ring
    simp only [E, sum_sub_distrib] at c
    rw [sa, sb] at c
    simp only [← mul_sum, sH] at c
    apply mul_left_cancel₀ hn
    change N * _ = N * (x * D - N * F)
    linear_combination -c

lemma next_both (a b : Vec n) :
    rootPoly a ⊞[n+1] rootPoly b =
      ((n:ℝ)+1)⁻¹ • derivative (full a b) := by
  rw [conv_succ (natDegree_rootPoly a).le, normDeriv, conv_smul_right,
    full, conv_comm (rootPoly a) (rootPoly b), derivative_conv_left (natDegree_rootPoly _).le,
    conv_comm (derivative _)]
  push_cast
  rfl

lemma next_insert (a b : Vec n) (w : ℝ) :
    ((X-C w)*rootPoly a) ⊞[n+1] rootPoly b =
      ((n:ℝ)+1)⁻¹ • (((n:ℝ)+1) • full a b + ∑ i, (a i-w) • slopeP a b i) := by
  rw [conv_comm, conv_succ (natDegree_rootPoly b).le, normDeriv, conv_smul_right,
    conv_comm (rootPoly b), insert_deriv, conv_add_left, conv_smul_left, sum_conv]
  simp only [conv_smul_left, full, slopeP, Nat.cast_add, Nat.cast_one]

lemma obs_next_insert (a b : Vec n) (φ : Obs) (w : ℝ) :
    φ (((X-C w)*rootPoly a) ⊞[n+1] rootPoly b) =
      ((n:ℝ)+1)⁻¹ * (((n:ℝ)+1) * φ (full a b) + dot a (obsSlope a b φ)
        - w * φ (derivative (full a b))) := by
  rw [next_insert, map_smul, smul_eq_mul, map_add, map_smul, smul_eq_mul,
    map_sum, ← sum_obsSlope]
  simp only [dot, obsSlope, map_smul, smul_eq_mul, sub_mul, sum_sub_distrib, ← mul_sum]
  ring

end HHS
end
end

/-! ## SharpDrop -/
section
noncomputable section
open Finset Polynomial FiniteFree
namespace HHS
variable {d : ℕ}

/-- The shorter list and all identities we need about its two removed roots. -/
structure Drops (a : Vec (d+2)) (i k : Fin (d+2)) (p : Vec d) : Prop where
  first : omitRoot a i = (X - C (a k)) * rootPoly p
  last : omitRoot a k = (X - C (a i)) * rootPoly p
  sum : ∑ u, p u = (∑ u, a u) - a i - a k
  norm : sq p = sq a - (a i)^2 - (a k)^2

lemma drops_exists (a : Vec (d+2)) {i k : Fin (d+2)} (hik : i ≠ k) :
    ∃ p : Vec d, Drops a i k p := by
  obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq (Ne.symm hik)
  let p : Vec d := (a ∘ i.succAbove) ∘ j.succAbove
  have h₁ : omitRoot a i = (X - C (a k)) * rootPoly p := by
    rw [omit_succ, rootPoly_eq_X_sub_C_mul (a ∘ i.succAbove) j, Function.comp_apply, hj]
  have h₂ : omitRoot a k = (X - C (a i)) * rootPoly p := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero (a k))
    rw [factor_at, ← factor_at a i, h₁]
    ring
  refine ⟨p, h₁, h₂, ?_, ?_⟩
  · rw [Fin.sum_univ_succAbove a i,
      Fin.sum_univ_succAbove (fun u ↦ a (i.succAbove u)) j, hj]
    simp only [p, Function.comp_apply]
    ring
  · rw [sq, sq, Fin.sum_univ_succAbove (fun u ↦ a u ^ 2) i,
      Fin.sum_univ_succAbove (fun u ↦ a (i.succAbove u) ^ 2) j, hj]
    simp only [p, Function.comp_apply]
    ring

lemma Drops.sub {a : Vec (d+2)} {i k : Fin (d+2)} {p : Vec d} (h : Drops a i k p) :
    omitRoot a i - omitRoot a k = (a i - a k) • rootPoly p := by
  rw [h.first, h.last, smul_eq_C_mul, map_sub]
  ring

def scaleD (a b : Vec (d+2)) (i k j l : Fin (d+2)) : ℝ :=
  (a i - a k) * (b j - b l) * ((d:ℝ)+1)⁻¹

variable {a b : Vec (d+2)} {i k j l : Fin (d+2)} {p q : Vec d}

lemma dd_obsH (hp : Drops a i k p) (hq : Drops b j l q) (φ : Obs) :
    dd (obsH a b φ) i k j l = scaleD a b i k j l * φ (derivative (full p q)) := by
  unfold dd obsH minorP
  rw [show ∀ x y z : ℝ, x-y+z = x-(y-z) from fun x y z ↦ by ring]
  rw [← map_sub, ← map_sub, ← map_sub, ← conv_sub_left, ← conv_sub_left,
    ← conv_sub_right, hp.sub, hq.sub, conv_smul_left, conv_smul_right]
  change φ ((a i-a k) • (b j-b l) • (rootPoly p ⊞[d+1] rootPoly q)) = _
  rw [next_both]
  simp only [map_smul, smul_eq_mul, scaleD]
  ring

lemma edgediff (hp : Drops a i k p) (hq : Drops b j l q) (φ : Obs) :
    obsH a b φ k j - obsH a b φ k l =
      (b j-b l) * (((d:ℝ)+1)⁻¹ * (((d:ℝ)+1)*φ (full p q)
         + dot p (obsSlope p q φ) - a i * φ (derivative (full p q)))) := by
  unfold obsH minorP
  rw [← map_sub, ← conv_sub_right, hq.sub, hp.last, conv_smul_right, map_smul, smul_eq_mul]
  exact congrArg ((b j-b l) * ·) (obs_next_insert p q φ (a i))

lemma edgediff' (hp : Drops a i k p) (hq : Drops b j l q) (φ : Obs) :
    obsH a b φ i l - obsH a b φ k l =
      (a i-a k) * (((d:ℝ)+1)⁻¹ * (((d:ℝ)+1)*φ (full p q)
         + dot q (obsSlope q p φ) - b j * φ (derivative (full p q)))) := by
  simpa only [obsH, minor_swap a b, full_swap p q] using edgediff hq hp φ

/-- The mixed first moment has no terms at the two deleted indices. -/
lemma dd_obsW (hp : Drops a i k p) (hq : Drops b j l q) (φ : Obs) :
    dd (obsW a b φ) i k j l =
      scaleD a b i k j l * (dot p (obsSlope p q φ) - dot q (obsSlope q p φ)) := by
  have L : dd (obsW a b φ) i k j l =
      (a i - b j)*dd (obsH a b φ) i k j l
       + (a i-a k)*(obsH a b φ k j - obsH a b φ k l)
       - (b j-b l)*(obsH a b φ i l - obsH a b φ k l) := by
    unfold dd obsW
    ring
  rw [L, dd_obsH hp hq, edgediff hp hq, edgediff' hp hq, scaleD]
  ring

/-- Multiplying a deleted minor by its missing factor eliminates the derivative
in the mixed difference. -/
lemma dd_obsC (hp : Drops a i k p) (hq : Drops b j l q) (x : ℝ) :
    dd (obsC a b (φev x)) i k j l =
      -((d+2:ℕ):ℝ) * scaleD a b i k j l * φev x (full p q) := by
  let H := obsH a b (φev x)
  have L : dd (obsC a b (φev x)) i k j l =
      (x - (a i + b j))*dd H i k j l
       - (a i-a k)*(H k j - H k l) - (b j-b l)*(H i l - H k l) := by
    simp only [dd, eval_obsC, H]
    ring
  unfold H at L
  rw [L, dd_obsH hp hq, edgediff hp hq, edgediff' hp hq]
  push_cast
  linear_combination (norm := (unfold scaleD; ring))
    -(scaleD a b i k j l)*obs_euler p q x

end HHS
end
end

/-! ## SharpSum -/
section
/-! Sums over ordered pairs in both inputs. All factors of four are explicit. -/
noncomputable section
open Finset
namespace HHS
variable {n : ℕ}

abbrev Edge (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ
def es (f : Edge n) : ℝ := ∑ i, ∑ k, ∑ j, ∑ l, f i k j l
def diff (Z : Mat n) : Edge n := fun i k j l ↦ dd Z i k j l
def edot (f g : Edge n) : ℝ := es fun i k j l ↦ f i k j l * g i k j l

lemma es_add (f g : Edge n) :
    es (fun i k j l ↦ f i k j l + g i k j l) = es f + es g := by
  simp only [es, sum_add_distrib]
lemma es_sub (f g : Edge n) :
    es (fun i k j l ↦ f i k j l - g i k j l) = es f - es g := by
  simp only [es, sum_sub_distrib]
lemma es_mul (c : ℝ) (f : Edge n) :
    es (fun i k j l ↦ c * f i k j l) = c * es f := by
  simp only [es, ← mul_sum]
lemma es_le {f g : Edge n} (h : ∀ i k j l, f i k j l ≤ g i k j l) : es f ≤ es g :=
  sum_le_sum fun i _ ↦ sum_le_sum fun k _ ↦ sum_le_sum fun j _ ↦ sum_le_sum fun l _ ↦ h i k j l
lemma es_pairing (f : Edge n) (h₁ : ∀ i k j l, f k i j l = - f i k j l)
    (h₂ : ∀ i k j l, f i k l j = - f i k j l) (H : Mat n) :
    edot (diff H) f = 4 * es fun i k j l ↦ H i j * f i k j l := by
  have b : es (fun i k j l ↦ H i l * f i k j l) = - es fun i k j l ↦ H i j * f i k j l := by
    unfold es
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [sum_comm]
    simp only [show ∀ j l, H i l * f i k j l = -(H i l * f i k l j) from
      fun j l ↦ by rw [h₂ i k j l]; ring, sum_neg_distrib]
  have a : ∀ Z : Mat n, es (fun i k j l ↦ Z k j * f i k j l) =
      - es fun i k j l ↦ Z i j * f i k j l := by
    intro Z
    unfold es
    rw [sum_comm]
    simp only [show ∀ i k j l, Z k j * f i k j l = -(Z k j * f k i j l) from
      fun i k j l ↦ by rw [h₁ i k j l]; ring, sum_neg_distrib]
  have c : es (fun i k j l ↦ H k l * f i k j l) = - es fun i k j l ↦ H i l * f i k j l := by
    unfold es
    rw [sum_comm]
    simp only [show ∀ i k j l, H k l * f i k j l = -(H k l * f k i j l) from
      fun i k j l ↦ by rw [h₁ i k j l]; ring, sum_neg_distrib]
  simp only [edot, diff, dd, add_mul, sub_mul, es_add, es_sub, c, a H, b]
  ring

lemma dd_left (Z : Mat n) (i k j l : Fin n) :
    dd Z k i j l = -dd Z i k j l := by unfold dd; ring
lemma dd_right (Z : Mat n) (i k j l : Fin n) :
    dd Z i k l j = -dd Z i k j l := by unfold dd; ring
lemma edot_comm (f g : Edge n) : edot f g = edot g f := by
  simp only [edot, mul_comm]

lemma es_diff (H Z : Mat n) (hz : Bal Z) :
    edot (diff H) (diff Z) = 4 * (n:ℝ)^2 * innerM H Z := by
  rw [es_pairing (diff Z) (dd_left Z) (dd_right Z)]
  have t (i j : Fin n) :
      (∑ k, ∑ l, H i j * dd Z i k j l) = (n:ℝ)^2 * (H i j * Z i j) := by
    simp only [← mul_sum, dd, sum_add_distrib, sum_sub_distrib, hz.1, hz.2,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    ring
  unfold es diff innerM
  suffices p : ∀ i, (∑ k, ∑ j, ∑ l, H i j * dd Z i k j l) =
      (n:ℝ)^2 * (∑ j, H i j * Z i j) by
    simp only [p]
    rw [← mul_sum]
    ring
  intro i
  rw [sum_comm]
  simp only [t]
  rw [← mul_sum]


lemma es_diff_shift (H Z : Mat n) (z : ℝ)
    (hr : ∀ i, ∑ j, Z i j = n * z) (hc : ∀ j, ∑ i, Z i j = n * z) :
    edot (diff H) (diff Z) = 4 * (n:ℝ)^2 * (innerM H Z - (∑ i, ∑ j, H i j) * z) := by
  let W : Mat n := fun i j ↦ Z i j - z
  have hw : Bal W := by
    constructor <;> intro i <;> simp [W, sum_sub_distrib, hr, hc]
  have hW : diff W = diff Z := by
    funext i k j l
    unfold diff dd W
    ring
  rw [← hW, es_diff _ _ hw]
  simp only [innerM, W, mul_sub, sum_sub_distrib, ← sum_mul]

lemma es_group (H : Mat n) (f : Edge n) :
    es (fun i k j l ↦ H i j * f i k j l) =
      ∑ i, ∑ j, H i j * ∑ k, ∑ l, f i k j l := by
  unfold es
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  simp only [mul_sum]

def wt (a b : Vec n) (Z : Mat n) : Edge n :=
  fun i k j l ↦ (a i+a k+b j+b l) * dd Z i k j l

lemma wtrow (a : Vec n) (Z : Mat n) (hz : Bal Z) (i j : Fin n) :
    (∑ k, ∑ l, (a i+a k) * dd Z i k j l) =
      (n:ℝ)^2 * a i * Z i j + n * (∑ k, a k) * Z i j - n * leftVec a Z j := by
  have e (k : Fin n) : (∑ l, (a i+a k) * dd Z i k j l) =
      (n:ℝ) * (a i * Z i j + a k * Z i j - a i * Z k j - a k * Z k j) := by
    simp only [← mul_sum, dd, sum_add_distrib, sum_sub_distrib, hz.1,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp only [e]
  simp only [← mul_sum, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, hz.2, ← sum_mul, leftVec]
  ring

lemma wtcol (b : Vec n) (Z : Mat n) (hz : Bal Z) (i j : Fin n) :
    (∑ k, ∑ l, (b j+b l) * dd Z i k j l) =
      (n:ℝ)^2 * b j * Z i j + n * (∑ l, b l) * Z i j - n * rightVec b Z i := by
  let Y : Mat n := fun i j ↦ Z j i
  have hy : Bal Y := ⟨hz.2,hz.1⟩
  have e (k l : Fin n) : dd Z i k j l = dd Y j l i k := by unfold dd Y; ring
  rw [sum_comm]
  simp only [e]
  exact wtrow b Y hy j i

lemma bal_left_zero (H : Mat n) (h : Bal H) (x : Vec n) :
    (∑ i, ∑ j, H i j * x i) = 0 := by
  simp only [← sum_mul, h.1, zero_mul, sum_const_zero]
lemma bal_right_zero (H : Mat n) (h : Bal H) (y : Vec n) :
    (∑ i, ∑ j, H i j * y j) = 0 := by
  rw [sum_comm]
  simp only [← sum_mul, h.2, zero_mul, sum_const_zero]
lemma es_weight (a b : Vec n) (H Z : Mat n) (hh : Bal H) (hz : Bal Z) :
    edot (diff H) (wt a b Z) =
      4 * (n:ℝ)^2 * (∑ i, ∑ j, H i j * ((a i+b j)*Z i j))
        + 4*n*((∑ i, a i)+(∑ j,b j))*innerM H Z := by
  have h₁ (i k j l) : wt a b Z k i j l = -wt a b Z i k j l := by
    unfold wt; rw [dd_left Z i k]; ring
  have h₂ (i k j l) : wt a b Z i k l j = -wt a b Z i k j l := by
    unfold wt; rw [dd_right Z i k j l]; ring
  rw [es_pairing _ h₁ h₂, es_group]
  have hw i j : (∑ k, ∑ l, wt a b Z i k j l) =
      (n:ℝ)^2 * ((a i+b j)*Z i j) + n*((∑ i,a i)+(∑ j,b j))*Z i j -
        n * leftVec a Z j - n * rightVec b Z i := by
    have h k l : wt a b Z i k j l =
        (a i+a k)*dd Z i k j l + (b j+b l)*dd Z i k j l := by unfold wt; ring
    simp only [h, sum_add_distrib, wtrow a Z hz, wtcol b Z hz]
    ring
  have hw' i j : H i j * (∑ k, ∑ l, wt a b Z i k j l) =
      (n:ℝ)^2 * (H i j * ((a i+b j)*Z i j))
        + n*((∑ i,a i)+(∑ j,b j))*(H i j* Z i j)
        - n * (H i j * leftVec a Z j) - n * (H i j * rightVec b Z i) := by
    rw [hw]
    ring
  simp only [hw', sum_sub_distrib, sum_add_distrib, ← mul_sum, bal_right_zero H hh,
    bal_left_zero H hh, innerM]
  ring


def rest (a b : Vec n) : Edge n :=
  fun i k j l ↦ sq a + sq b - (a i^2 + a k^2 + b j^2 + b l^2)

lemma es_rest (a b : Vec n) (Z : Mat n) (hz : Bal Z) :
    es (fun i k j l ↦ rest a b i k j l * (dd Z i k j l)^2) =
      4 * (n:ℝ)^2 * ((sq a + sq b) * msq Z - msq (leftM a Z) - msq (rightM b Z))
        - 4 * n * (sq a + sq b) * msq Z := by
  let A : Vec n := fun i ↦ a i^2
  let B : Vec n := fun i ↦ b i^2
  have s : (∑ i, ∑ j, Z i j * ((A i + B j) * Z i j)) =
      msq (leftM a Z) + msq (rightM b Z) := by
    unfold msq leftM rightM A B
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  have e (i k j l : Fin n) : rest a b i k j l * (dd Z i k j l)^2 =
      (sq a+sq b) * (diff Z i k j l * diff Z i k j l)
         - diff Z i k j l * wt A B Z i k j l := by
    unfold rest diff wt A B
    ring
  simp only [e]
  rw [es_sub, es_mul]
  change (sq a + sq b) * edot (diff Z) (diff Z) - edot (diff Z) (wt A B Z) = _
  rw [es_diff _ _ hz, es_weight _ _ _ _ hz hz, s, show innerM Z Z = msq Z by
        simp only [msq, innerM, pow_two]]
  change (sq a+sq b)*(4 * (n:ℝ)^2 * msq Z) -
    (4 * (n:ℝ)^2 * _ + 4*n*(sq a + sq b)*msq Z) = _
  ring
end HHS
end
end

/-! ## SharpGram -/
section
/-! The ordinary Bézout identity and the exact Gram expansion. -/
noncomputable section
open Finset Polynomial FiniteFree
namespace HHS

variable {n d : ℕ}
def short (a : Vec (d+2)) (i k : Fin (d+2)) : Vec d :=
  if h : i ≠ k then Classical.choose (drops_exists a h) else 0

lemma short_ok (a : Vec (d+2)) {i k : Fin (d+2)} (h : i ≠ k) :
    Drops a i k (short a i k) := by
  rw [short, dite_eq_left h]
  exact Classical.choose_spec (drops_exists a h)

def edgePoly (a b : Vec (d+2)) (i k j l : Fin (d+2)) (s : Fin d) : ℝ[X] :=
  scaleD a b i k j l • omitRoot (rootMap (short a i k) (short b j l)) s

def edgeG (a b : Vec (d+2)) (φ ψ : Obs) : Edge (d+2) :=
  fun i k j l ↦ ∑ s, φ (edgePoly a b i k j l s) * ψ (edgePoly a b i k j l s)

lemma edgeG_eq (a b : Vec (d+2)) (φ ψ : Obs) (i k j l : Fin (d+2)) :
    edgeG a b φ ψ i k j l = (scaleD a b i k j l)^2 *
       dot (obsOut (short a i k) (short b j l) φ)
         (obsOut (short a i k) (short b j l) ψ) := by
  simp only [edgeG, edgePoly, map_smul, smul_eq_mul, dot, obsOut, mul_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  ring

lemma eval_factor_at (a : Vec n) (i : Fin n) (x : ℝ) :
    φev x (rootPoly a) = (x-a i)*φev x (omitRoot a i) := by
  rw [← factor_at a i]
  simp

lemma bezout (a b : Vec n) (x y : ℝ) :
    φev x (derivative (full a b)) * φev y (full a b) -
      φev x (full a b) * φev y (derivative (full a b)) =
      (y-x)*dot (obsOut a b (φev x)) (obsOut a b (φev y)) := by
  rw [← sum_obsOut, ← sum_obsOut, dot, sum_mul, mul_sum, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← full_eq, eval_factor_at _ i y, eval_factor_at _ i x]
  unfold obsOut
  ring

lemma edgeH_eq (a b : Vec (d+2)) (φ : Obs) (i k j l : Fin (d+2)) :
    dd (obsH a b φ) i k j l =
     scaleD a b i k j l * φ (derivative (full (short a i k) (short b j l))) := by
  by_cases hi : i = k
  · subst k; simp [dd, scaleD]
  by_cases hj : j = l
  · subst l; simp [dd, scaleD]
  exact dd_obsH (short_ok a hi) (short_ok b hj) φ

lemma edgeC_eq (a b : Vec (d+2)) (x : ℝ) (i k j l : Fin (d+2)) :
    dd (obsC a b (φev x)) i k j l =
     -((d+2:ℕ):ℝ) * scaleD a b i k j l * φev x (full (short a i k) (short b j l)) := by
  by_cases hi : i = k
  · subst k; simp [dd, scaleD]
  by_cases hj : j = l
  · subst l; simp [dd, scaleD]
  exact dd_obsC (short_ok a hi) (short_ok b hj) x

lemma edge_skew (a b : Vec (d+2)) (x y : ℝ) (i k j l : Fin (d+2)) :
    diff (obsH a b (φev x)) i k j l * diff (obsC a b (φev y)) i k j l -
    diff (obsH a b (φev y)) i k j l * diff (obsC a b (φev x)) i k j l =
      (-((d+2:ℕ):ℝ) * (y-x)) * edgeG a b (φev x) (φev y) i k j l := by
  unfold diff
  rw [edgeH_eq, edgeH_eq, edgeC_eq, edgeC_eq, edgeG_eq]
  linear_combination -((d+2:ℕ):ℝ) * (scaleD a b i k j l)^2 *
    bezout (short a i k) (short b j l) x y


lemma sum_obsH_all (a b : Vec n) (φ : Obs) :
    ∑ i, ∑ j, obsH a b φ i j = (n:ℝ)*φ (derivative (full a b)) := by
  simp only [sum_obsH, ← mul_sum, sum_obsSlope]

lemma hc_skew (a b : Vec n) (x y : ℝ) :
    innerM (obsH a b (φev x)) (obsC a b (φev y)) -
      innerM (obsH a b (φev y)) (obsC a b (φev x)) =
        (y-x)*innerM (obsH a b (φev x)) (obsH a b (φev y)) := by
  simp only [innerM, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [eval_obsC,eval_obsC]
  ring

lemma edot_hc (a b : Vec n) (x y : ℝ) :
    edot (diff (obsH a b (φev x))) (diff (obsC a b (φev y))) =
      4 * (n:ℝ)^2 * (innerM (obsH a b (φev x)) (obsC a b (φev y))
        - n*φev x (derivative (full a b)) * φev y (full a b)) := by
  rw [es_diff_shift _ _ _ (sum_obsC a b (φev y)) (sum_obsC_col a b (φev y)), sum_obsH_all]

def gapG (a b : Vec (d+2)) (φ ψ : Obs) : ℝ :=
  4 * ((d+2:ℕ):ℝ)^2 * dot (obsOut a b φ) (obsOut a b ψ)
    - 4*((d+2:ℕ):ℝ) * innerM (obsH a b φ) (obsH a b ψ) - es (edgeG a b φ ψ)

lemma gapG_skew (a b : Vec (d+2)) (x y : ℝ) :
    (y-x) * gapG a b (φev x) (φev y) = 0 := by
  have h : edot (diff (obsH a b (φev x))) (diff (obsC a b (φev y))) -
      edot (diff (obsH a b (φev y))) (diff (obsC a b (φev x))) =
      (-((d+2:ℕ):ℝ) * (y-x)) * es (edgeG a b (φev x) (φev y)) := by
    unfold edot
    rw [← es_sub, ← es_mul]
    exact congrArg es (funext fun i ↦ funext fun k ↦ funext fun j ↦ funext fun l ↦
      edge_skew a b x y i k j l)
  rw [edot_hc, edot_hc] at h
  apply mul_left_cancel₀ (a := ((d+2:ℕ):ℝ)) (by positivity)
  unfold gapG
  linear_combination -h + 4*((d+2:ℕ):ℝ)^2 * hc_skew a b x y
    -4*((d+2:ℕ):ℝ)^3 * bezout a b x y

/-- Lift the identity in the second variable, including the diagonal. -/
lemma represent_gapG (a b : Vec (d+2)) (φ : Obs) :
    ∃ p : ℝ[X], ∀ ψ : Obs, gapG a b φ ψ = ψ p := by
  refine ⟨(4 * ((d+2:ℕ):ℝ)^2) • (∑ i, φ (omitRoot (rootMap a b) i) • omitRoot (rootMap a b) i)
      - (4 * ((d+2:ℕ):ℝ)) • (∑ i, ∑ j, φ (minorP a b i j) • minorP a b i j)
      - (∑ i, ∑ k, ∑ j, ∑ l, ∑ s, φ (edgePoly a b i k j l s) • edgePoly a b i k j l s), ?_⟩
  intro ψ
  simp only [map_sub, map_smul, map_sum, smul_eq_mul, gapG, dot, obsOut, innerM, obsH, es, edgeG]

lemma gapG_comm (a b : Vec (d+2)) (φ ψ : Obs) :
    gapG a b φ ψ = gapG a b ψ φ := by
  simp only [gapG, dot, innerM, es, edgeG, mul_comm]

lemma gapG_eval (a b : Vec (d+2)) (x : ℝ) (ψ : Obs) :
    gapG a b (φev x) ψ = 0 := by
  obtain ⟨p,hp⟩ := represent_gapG a b (φev x)
  have h : (X-C x)*p = 0 := by
    apply Polynomial.funext
    intro y
    have hxy := gapG_skew a b x y
    rw [hp, φev_eq] at hxy
    simpa only [eval_mul, eval_sub, eval_X, eval_C, eval_zero] using hxy
  rw [hp, (mul_eq_zero.mp h).resolve_left (X_sub_C_ne_zero _), map_zero]

theorem gapG_eq (a b : Vec (d+2)) (φ ψ : Obs) :
    gapG a b φ ψ = 0 := by
  obtain ⟨p,hp⟩ := represent_gapG a b φ
  have h : p = 0 := by
    apply Polynomial.funext
    intro x
    rw [← φev_eq, ← hp, gapG_comm, gapG_eval, eval_zero]
  rw [hp, h, map_zero]

theorem energy_eq (a b : Vec (d+2)) (φ : Obs) :
    es (edgeG a b φ φ) =
      4*((d+2:ℕ):ℝ)^2 * sq (obsOut a b φ) - 4*((d+2:ℕ):ℝ)*msq (obsH a b φ) := by
  have h := gapG_eq a b φ φ
  rw [gapG, sub_eq_zero] at h
  simpa only [sq, dot, msq, innerM, pow_two] using h.symm

theorem energy_nonneg (a b : Vec (d+2)) (φ : Obs) :
    msq (obsH a b φ) ≤ ((d+2:ℕ):ℝ) * sq (obsOut a b φ) := by
  have h : 0 ≤ es (edgeG a b φ φ) := by
    unfold es edgeG
    exact sum_nonneg fun i _ ↦ sum_nonneg fun k _ ↦ sum_nonneg fun j _ ↦
      sum_nonneg fun l _ ↦ sum_nonneg fun s _ ↦ mul_self_nonneg _
  rw [energy_eq] at h
  apply le_of_mul_le_mul_left _ (show 0 < 4*((d+2:ℕ):ℝ) by positivity)
  linarith only [h]

end HHS
end
end

/-! ## SharpMeans -/
section
/-! Orthogonality of the row, column and interaction terms, including at multiplicities. -/
noncomputable section
open Finset Polynomial FiniteFree
namespace HHS

variable {n : ℕ}
def shiftV (u : Vec n) (m : ℝ) : Vec n := fun i ↦ u i - m
def residual (H : Mat n) (u v : Vec n) (m : ℝ) : Mat n :=
  fun i j ↦ H i j - u i - v j + m

lemma shift_centered {u : Vec n} {m : ℝ} (hu : ∑ i, u i = n * m) :
    Centered (shiftV u m) := by
  simp [shiftV, Centered, sum_sub_distrib, hu]

lemma residual_bal {H : Mat n} {u v : Vec n} {m : ℝ}
    (hr : ∀ i, ∑ j, H i j = n * u i) (hc : ∀ j, ∑ i, H i j = n * v j)
    (hu : ∑ i, u i = n * m) (hv : ∑ j, v j = n * m) :
    Bal (residual H u v m) := by
  constructor <;> intro i <;>
    simp only [residual, sum_add_distrib, sum_sub_distrib, hr, hc, hu, hv, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul] <;> ring

lemma orthogonal_rows {H : Mat n} {u v : Vec n} {m : ℝ}
    (h : Bal H) (hu : Centered u) (hv : Centered v) :
    msq (fun i j ↦ H i j + u i + v j + m) =
      msq H + n * (sq u + sq v) + (n:ℝ)^2 * m^2 := by
  have e (i j : Fin n) :
      (H i j + u i + v j + m)^2 =
        (H i j)^2 + (u i)^2 + (v j)^2 + m^2 +
        2 * (H i j * u i + H i j * v j + H i j * m + u i * v j + u i * m + v j * m) := by ring
  have b : (∑ i : Fin n, ∑ j, u i * v j) = 0 := by
    unfold Centered at hv
    simp only [← mul_sum, hv, mul_zero, sum_const_zero]
  have c : (∑ i, ∑ _j : Fin n, u i * m) = 0 := by
    unfold Centered at hu
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← sum_mul,
      hu, zero_mul, mul_zero]
  have d : (∑ _i : Fin n, ∑ j, v j * m) = 0 := by
    unfold Centered at hv
    simp only [← sum_mul, hv, zero_mul, sum_const_zero]
  unfold msq
  simp only [e, sum_add_distrib]
  simp only [← mul_sum]
  simp only [sum_add_distrib, bal_left_zero H h, bal_right_zero H h, b, c, d]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, sq]
  ring

lemma decomp_residual {H : Mat n} {u v : Vec n} {m : ℝ}
    (hr : ∀ i, ∑ j, H i j = n * u i) (hc : ∀ j, ∑ i, H i j = n * v j)
    (hu : ∑ i, u i = n * m) (hv : ∑ j, v j = n * m) :
    msq H = msq (residual H u v m) +
      n * (sq (shiftV u m) + sq (shiftV v m)) + (n:ℝ)^2 * m^2 := by
  rw [← orthogonal_rows (residual_bal hr hc hu hv) (shift_centered hu) (shift_centered hv)]
  apply congrArg msq
  funext i j
  unfold residual shiftV
  ring

lemma msq_nonneg (H : Mat n) : 0 ≤ msq H :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

lemma shifted_energy (a b : Vec n) (φ : Obs) (m : ℝ)
    (hm : φ (derivative (full a b)) = n * m) :
    sq (shiftV (obsSlope a b φ) m) + sq (shiftV (obsSlope b a φ) m) ≤
      sq (obsOut a b φ) - n*m^2 := by
  have hu : ∑ i, obsSlope a b φ i = n*m := by rw [sum_obsSlope, hm]
  have hv : ∑ i, obsSlope b a φ i = n*m := by rw [sum_obsSlope, full_swap a b, hm]
  have hf : ∑ i, obsOut a b φ i = n*m := by rw [sum_obsOut, hm]
  match n with
  | 0 => simp [sq]
  | 1 =>
    simp only [Fin.sum_univ_one, Nat.cast_one, one_mul] at hu hv hf
    simp [sq, shiftV, hu, hv, hf]
  | k + 2 =>
    have h₁ := decomp_residual (sum_obsH a b φ) (sum_obsH_col a b φ) hu hv
    have h₂ := energy_nonneg a b φ
    have h₃ := msq_nonneg (residual (obsH a b φ) (obsSlope a b φ) (obsSlope b a φ) m)
    apply le_of_mul_le_mul_left _ (show 0 < ((k+2:ℕ):ℝ) by positivity)
    linarith only [h₁, h₂, h₃]

def theta (a b : Vec n) (φ : Obs) : Mat n :=
  residual (obsH a b φ) (obsSlope a b φ) (obsSlope b a φ) 0

lemma obs_means (a b : Vec n) (φ : Obs) (hf : Centered (obsOut a b φ)) :
    Centered (obsSlope a b φ) ∧ Centered (obsSlope b a φ) := by
  unfold Centered at *
  rw [sum_obsOut] at hf
  rw [sum_obsSlope, sum_obsSlope, full_swap a b]
  exact ⟨hf,hf⟩

lemma theta_bal (a b : Vec n) (φ : Obs) (hf : Centered (obsOut a b φ)) :
    Bal (theta a b φ) := by
  obtain ⟨hu,hv⟩ := obs_means a b φ hf
  unfold Centered at *
  exact residual_bal (sum_obsH a b φ) (sum_obsH_col a b φ)
    (by rw [hu, mul_zero]) (by rw [hv, mul_zero])

lemma theta_energy (a b : Vec n) (φ : Obs) (hf : Centered (obsOut a b φ)) :
    msq (obsH a b φ) = msq (theta a b φ) +
        n * (sq (obsSlope a b φ) + sq (obsSlope b a φ)) := by
  obtain ⟨hu,hv⟩ := obs_means a b φ hf
  unfold Centered at *
  have h0 (v : Vec n) : shiftV v 0 = v := by funext i; simp [shiftV]
  simpa [theta, h0] using decomp_residual (m := 0) (sum_obsH a b φ) (sum_obsH_col a b φ)
    (by rw [hu, mul_zero]) (by rw [hv, mul_zero])

lemma diff_theta (a b : Vec n) (φ : Obs) :
    diff (theta a b φ) = diff (obsH a b φ) := by
  funext i k j l
  unfold diff theta residual dd
  ring

end HHS
end
end

/-! ## SharpLocal -/
section
/-! The local energy comparison on each double deletion. -/
noncomputable section
open Finset Polynomial FiniteFree
namespace HHS
variable {n d : ℕ}

lemma young_dot (p u : Vec n) (s z : ℝ) :
    2*s*z*dot p u ≤ s^2*sq u + z^2*sq p := by
  unfold dot sq
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  linarith only [sq_nonneg (s*u i - z*p i)]

lemma dot_shift (p u : Vec n) (m : ℝ) :
    dot p (shiftV u m) = dot p u - (∑ i,p i)*m := by
  simp only [shiftV, dot, mul_sub, sum_sub_distrib, ← sum_mul]

lemma shifted_comparison (p q : Vec n) (φ : Obs) (t z m : ℝ)
    (hm : φ (derivative (full p q)) = n*m) :
    2*t*z * (dot p (obsSlope p q φ) - dot q (obsSlope q p φ)
        - ((∑ i,p i) - (∑ i,q i))*m) ≤
      t^2 * (sq (obsOut p q φ) - n*m^2) + (sq p + sq q)*z^2 := by
  have e := mul_le_mul_of_nonneg_left (shifted_energy p q φ m hm) (sq_nonneg t)
  have h₁ := young_dot p (shiftV (obsSlope p q φ) m) t z
  have h₂ := young_dot q (shiftV (obsSlope q p φ) m) (-t) z
  rw [dot_shift] at h₁ h₂
  linarith only [e,h₁,h₂]

variable {a b : Vec (d+2)} {i k j l : Fin (d+2)} {p q : Vec d}

lemma valid_local (hd : 0 < d) (ha : Centered a) (hb : Centered b)
    (hp : Drops a i k p) (hq : Drops b j l q)
    (φ : Obs) (t z : ℝ) :
    2*t*(dd (obsW a b φ) i k j l * z) -
      (2*t/(d:ℝ))*(dd (obsH a b φ) i k j l * ((-a i + -a k + b j + b l)*z)) ≤
      t^2 * ((scaleD a b i k j l)^2 * dot (obsOut p q φ) (obsOut p q φ)) -
        (t^2/(d:ℝ))*(dd (obsH a b φ) i k j l * dd (obsH a b φ) i k j l) +
        rest a b i k j l * z^2 := by
  let m := φ (derivative (full p q)) / (d:ℝ)
  have hd' : (d:ℝ) ≠ 0 := by positivity
  have hm : φ (derivative (full p q)) = d*m := (mul_div_cancel₀ _ hd').symm
  have h := shifted_comparison p q φ (t * scaleD a b i k j l) z m hm
  unfold Centered at ha hb
  rw [hp.sum, hq.sum, ha, hb, hp.norm, hq.norm] at h
  rw [dd_obsW hp hq, dd_obsH hp hq, hm, rest,
      show dot (obsOut p q φ) (obsOut p q φ) = sq (obsOut p q φ) by
        simp only [sq, dot, pow_two]]
  convert h using 1 <;> field_simp <;> ring

lemma local_energy (hd : 0 < d) (ha : Centered a) (hb : Centered b)
    (φ : Obs) (t : ℝ) (Z : Mat (d+2)) (i k j l : Fin (d+2)) :
    2*t*(diff (obsW a b φ) i k j l * diff Z i k j l) -
      (2*t/(d:ℝ))*(diff (obsH a b φ) i k j l * wt (-a) b Z i k j l) ≤
      t^2 * edgeG a b φ φ i k j l -
        (t^2/(d:ℝ))*(diff (obsH a b φ) i k j l * diff (obsH a b φ) i k j l) +
        rest a b i k j l * (dd Z i k j l)^2 := by
  rw [edgeG_eq]
  by_cases hi : i = k
  · subst k; simp [diff, dd, scaleD]
  by_cases hj : j = l
  · subst l; simp [diff, dd, scaleD]
  exact valid_local hd ha hb (short_ok a hi) (short_ok b hj) φ t (dd Z i k j l)

end HHS
end
end

/-! ## SharpMixed -/
section
/-! Keep the common doubly centered matrix when adding the mixed terms. -/
noncomputable section
open Finset
namespace HHS
variable {n d : ℕ}

lemma innerM_self (H : Mat n) : innerM H H = msq H := by
  simp only [msq, innerM, pow_two]

lemma innerM_projGap (a b : Vec n) (H Z : Mat n) (hh : Bal H) :
    innerM H (projGap a b Z) = ∑ i, ∑ j, H i j * ((b j - a i) * Z i j) := by
  unfold innerM projGap
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, bal_left_zero H hh,
    bal_right_zero H hh, sub_zero, add_zero]

lemma mixed_pair (a b : Vec n) (φ : Obs) (Z : Mat n)
    (hf : Centered (obsOut a b φ)) (hz : Bal Z) :
    innerM (obsW a b φ) Z =
      innerM (wedge a b (obsSlope a b φ) (obsSlope b a φ)) Z
       - innerM (theta a b φ) (projGap a b Z) := by
  rw [innerM_projGap _ _ _ _ (theta_bal a b φ hf)]
  have L (i j : Fin n) : obsW a b φ i j * Z i j =
      wedge a b (obsSlope a b φ) (obsSlope b a φ) i j * Z i j
       - theta a b φ i j * ((b j - a i)*Z i j)
       + Z i j * (a i * obsSlope a b φ i)
       - Z i j * (b j * obsSlope b a φ j) := by
    unfold obsW wedge theta residual
    ring
  unfold innerM
  simp only [L, sum_add_distrib, sum_sub_distrib, bal_left_zero Z hz,
    bal_right_zero Z hz, sub_zero, add_zero]

lemma dd_mixed (a b : Vec n) (φ : Obs) (Z : Mat n)
    (hf : Centered (obsOut a b φ)) (hz : Bal Z) :
    edot (diff (obsW a b φ)) (diff Z) =
     4 * (n:ℝ)^2 * (innerM (wedge a b (obsSlope a b φ) (obsSlope b a φ)) Z
       - innerM (theta a b φ) (projGap a b Z)) := by
  rw [es_diff _ _ hz, mixed_pair _ _ _ _ hf hz]

lemma dd_weighted (a b : Vec n) (φ : Obs) (Z : Mat n)
    (ha : Centered a) (hb : Centered b) (hf : Centered (obsOut a b φ)) (hz : Bal Z) :
    edot (diff (obsH a b φ)) (wt (-a) b Z) =
      4 * (n:ℝ)^2 * innerM (theta a b φ) (projGap a b Z) := by
  unfold Centered at ha hb
  rw [← diff_theta, es_weight _ _ _ _ (theta_bal a b φ hf) hz,
      innerM_projGap _ _ _ _ (theta_bal a b φ hf)]
  simp only [Pi.neg_apply, sum_neg_distrib, ha, hb, neg_zero, add_zero, mul_zero,
    zero_mul, sub_eq_neg_add]

lemma dd_theta (a b : Vec n) (φ : Obs) (hf : Centered (obsOut a b φ)) :
    edot (diff (obsH a b φ)) (diff (obsH a b φ)) =
      4 * (n:ℝ)^2 * msq (theta a b φ) := by
  rw [← diff_theta, es_diff _ _ (theta_bal a b φ hf), innerM_self]

lemma add_local {a b : Vec (d+2)} (hd : 0 < d) (ha : Centered a) (hb : Centered b)
    (φ : Obs) (t : ℝ) (Z : Mat (d+2)) :
    2*t*edot (diff (obsW a b φ)) (diff Z) -
      (2*t/(d:ℝ))*edot (diff (obsH a b φ)) (wt (-a) b Z) ≤
      t^2 * es (edgeG a b φ φ) -
        (t^2/(d:ℝ))*edot (diff (obsH a b φ)) (diff (obsH a b φ)) +
        es (fun i k j l ↦ rest a b i k j l * (dd Z i k j l)^2) := by
  unfold edot
  rw [← es_mul, ← es_mul, ← es_sub, ← es_mul (t^2), ← es_mul (t^2/(d:ℝ)),
    ← es_sub, ← es_add]
  exact es_le (local_energy hd ha hb φ t Z)

lemma complete_square (H Y : Mat n) (t : ℝ) :
    0 ≤ 4*t^2*msq H - 4*t*(n:ℝ)*innerM H Y + (n:ℝ)^2*msq Y := by
  have e (i j : Fin n) :
      (2*t*H i j-n*Y i j)^2 =
      4*t^2*(H i j)^2 - 4*t*n*(H i j*Y i j) + (n:ℝ)^2*(Y i j)^2 := by ring
  have h := msq_nonneg (fun i j ↦ 2*t*H i j-n*Y i j)
  simp only [msq,e,sum_add_distrib,sum_sub_distrib,← mul_sum] at h
  exact h

private lemma collapse {n d t W S F X N T Q L R Y : ℝ}
    (he : n = d+2) (hd : 0 < d)
    (h : 2*t*(4*n^2*(W-S)) - 2*t/d*(4*n^2*S) ≤
        t^2*(4*n^2*F - 4*n*(X+n*N)) - t^2/d*(4*n^2*X) +
          (4*n^2*(T*Q-L-R) - 4*n*T*Q))
    (hs : 0 ≤ 4*t^2*X - 4*t*n*S + n^2*Y) :
    2*t*W ≤ t^2*(F-N) + (n*(n-1)/(2*(n-2))*Y + (1-1/n)*T*Q-L-R) := by
  have hn : 0 < n := by linarith
  have he' : n-2 = d := by linarith
  rw [he']
  have h1 : 0 ≤ (n-1)/(2*n*d) := by
    exact div_nonneg (by linarith) (by positivity)
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 1/(4*n^2) by positivity)
  have hs' := mul_le_mul_of_nonneg_left hs h1
  rw [he] at h' hs' ⊢
  linear_combination (norm := (field_simp; ring_nf; exact le_rfl)) h' + hs'

/-- Mixed inequality in homogeneous variables. No regularity assumptions. -/
theorem mixed_bound {a b : Vec n} (hn : 3 ≤ n) (ha : Centered a) (hb : Centered b)
    (φ : Obs) (hf : Centered (obsOut a b φ)) (Z : Mat n) (hz : Bal Z) (t : ℝ) :
    2*t*innerM (wedge a b (obsSlope a b φ) (obsSlope b a φ)) Z ≤
      t^2*(sq (obsOut a b φ) - (sq (obsSlope a b φ) + sq (obsSlope b a φ))) + cost a b Z := by
  match n with
  | 0 | 1 => omega
  | d+2 =>
    have hd : 0 < d := by omega
    have h := add_local hd ha hb φ t Z
    rw [dd_mixed _ _ _ _ hf hz, dd_weighted _ _ _ _ ha hb hf hz, energy_eq,
      theta_energy _ _ _ hf, dd_theta _ _ _ hf, es_rest _ _ _ hz] at h
    exact collapse (n := ((d+2:ℕ):ℝ)) (d := (d:ℝ)) (by push_cast; rfl)
      (by positivity) h (complete_square (theta a b φ) (projGap a b Z) t)

end HHS
end
end

/-! ## SharpTest -/
section
/-!
# A balanced test matrix

The last rank-one term corrects the overlap of the two prescribed
contractions. Pairing the test with itself yields its norm without
expanding a double sum of squares.
-/

noncomputable section
open Finset
namespace HHS

variable {n : ℕ}

namespace TestAux

lemma sum_quot (x : Vec n) (d : ℝ) : (∑ i, x i / d) = (∑ i, x i) / d := by
  simp only [div_eq_mul_inv, sum_mul]

def trial (a b u v : Vec n) : Mat n := fun i j ↦
  a i * v j / sq a - u i * b j / sq b +
    (a i * b j) * (dot a u / (sq a * sq b))

lemma balanced {a b u v : Vec n} (ha : Centered a) (hb : Centered b)
    (hu : Centered u) (hv : Centered v) : Bal (trial a b u v) := by
  unfold Centered at ha hb hu hv
  constructor
  · intro i
    unfold trial
    rw [sum_add_distrib, sum_sub_distrib, sum_quot, sum_quot, ← sum_mul,
      ← mul_sum, ← mul_sum, ← mul_sum, hv, hb]
    ring
  · intro j
    unfold trial
    rw [sum_add_distrib, sum_sub_distrib, sum_quot, sum_quot, ← sum_mul,
      ← sum_mul, ← sum_mul, ← sum_mul, ha, hu]
    ring

lemma left {a b : Vec n} (u v : Vec n) (ha' : 0 < sq a) (hb' : 0 < sq b) :
    leftVec a (trial a b u v) = v := by
  funext j
  let c := dot a u / (sq a * sq b)
  calc
    leftVec a (trial a b u v) j =
        ∑ i, (a i ^ 2 * (v j / sq a) - (a i * u i) * (b j / sq b)
          + a i ^ 2 * (b j * c)) := by
      apply sum_congr rfl
      intro i _
      dsimp [trial, c]
      ring
    _ = sq a * (v j / sq a) - dot a u * (b j / sq b) + sq a * (b j * c) := by
      rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, ← sum_mul]
      rfl
    _ = v j := by
      dsimp [c]
      field_simp
      ring

lemma right {a b u v : Vec n} (ha' : 0 < sq a) (hb' : 0 < sq b)
    (ht : dot a u + dot b v = 0) : rightVec b (trial a b u v) = -u := by
  funext i
  let c := dot a u / (sq a * sq b)
  calc
    rightVec b (trial a b u v) i =
        ∑ j, ((b j * v j) * (a i / sq a) - b j ^ 2 * (u i / sq b)
          + b j ^ 2 * (a i * c)) := by
      apply sum_congr rfl
      intro j _
      dsimp [trial, c]
      ring
    _ = dot b v * (a i / sq a) - sq b * (u i / sq b) + sq b * (a i * c) := by
      rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, ← sum_mul]
      rfl
    _ = (-u) i := by
      rw [show dot b v = -dot a u by linarith, Pi.neg_apply]
      dsimp [c]
      field_simp
      ring

lemma outer_left (x y : Vec n) (Z : Mat n) :
    (∑ i, ∑ j, x i * y j * Z i j) = dot y (leftVec x Z) := by
  unfold dot leftVec
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

lemma outer_right (x y : Vec n) (Z : Mat n) :
    (∑ i, ∑ j, x i * y j * Z i j) = dot x (rightVec y Z) := by
  unfold dot rightVec
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

lemma inner_trial {a b u v : Vec n} {Z : Mat n}
    (hl : leftVec a Z = v) (hr : rightVec b Z = -u) :
    innerM (trial a b u v) Z =
      sq u / sq b + sq v / sq a - dot a u ^ 2 / (sq a * sq b) := by
  calc
    innerM (trial a b u v) Z = ∑ i, ∑ j,
        (a i * v j * Z i j / sq a - u i * b j * Z i j / sq b +
          (a i * b j * Z i j) * (dot a u / (sq a * sq b))) := by
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      unfold trial
      ring
    _ = _ := by
      simp only [sum_add_distrib, sum_sub_distrib, sum_quot, ← sum_mul]
      rw [outer_left a v Z, outer_right u b Z, outer_right a b Z, hl, hr]
      simp only [dot, sq, Pi.neg_apply, mul_neg, sum_neg_distrib, pow_two]
      ring

lemma msq_trial {a b u v : Vec n} (ha' : 0 < sq a) (hb' : 0 < sq b)
    (ht : dot a u + dot b v = 0) :
    msq (trial a b u v) = sq u / sq b + sq v / sq a - dot a u ^ 2 / (sq a * sq b) := by
  simpa only [msq, innerM, pow_two] using
    inner_trial (left u v ha' hb') (right ha' hb' ht)

lemma inner_wedge {a b u v : Vec n} {Z : Mat n}
    (hl : leftVec a Z = v) (hr : rightVec b Z = -u) :
    innerM (wedge a b u v) Z = sq u + sq v := by
  unfold innerM wedge
  simp only [sub_mul, sum_sub_distrib]
  rw [outer_left a v Z, outer_right u b Z, hl, hr]
  simp [dot, sq, pow_two, add_comm]

end TestAux

theorem exists_test {n : ℕ} (hn : 3 ≤ n) {a b u v : Vec n}
    (ha : Centered a) (hb : Centered b) (hu : Centered u) (hv : Centered v)
    (ha' : 0 < sq a) (hb' : 0 < sq b) (ht : dot a u + dot b v = 0) :
    ∃ Z : Mat n, Bal Z ∧ leftVec a Z = v ∧ rightVec b Z = -u ∧
      msq Z ≤ sq u / sq b + sq v / sq a ∧ innerM (wedge a b u v) Z = sq u + sq v := by
  -- The construction itself works in every dimension.
  have _ := hn
  have hl := TestAux.left u v ha' hb'
  have hr := TestAux.right ha' hb' ht
  refine ⟨TestAux.trial a b u v, TestAux.balanced ha hb hu hv, hl, hr, ?_,
    TestAux.inner_wedge hl hr⟩
  rw [TestAux.msq_trial ha' hb' ht]
  exact sub_le_self _ (by positivity)

end HHS
end
end

/-! ## SharpScalar -/
section
/-! Scalar optimization for the stability constant. -/

noncomputable section
namespace HHS
namespace ScalarAux

def lead (A B t : ℝ) : ℝ := (1+t) * A^2 / 2 + (1+t⁻¹) * A * B

def tail (A B : ℝ) : ℝ := A * (A+B) + A * B / 3

lemma root_bounds : (5:ℝ) / 3 ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 2 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hp := Real.sqrt_nonneg 3
  constructor <;> nlinarith

lemma lead_bound (A B : ℝ) :
    lead A B (Real.sqrt 3 - 1) ≤ K * (A+B)^2 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hi : (Real.sqrt 3 - 1)⁻¹ = (Real.sqrt 3 + 1) / 2 := by
    rw [inv_eq_one_div, div_eq_iff (by linarith [root_bounds.1] : Real.sqrt 3 - 1 ≠ 0)]
    nlinarith
  have h : K * (A+B)^2 - lead A B (Real.sqrt 3 - 1) =
      ((Real.sqrt 3 - 1) * A - (Real.sqrt 3 + 1) * B)^2 / 8 := by
    unfold K lead
    rw [hi]
    linear_combination -((A-B)^2 / 8) * hs
  rw [← sub_nonneg, h]
  positivity

lemma tail_bound (A B : ℝ) :
    2 * lead A B (2/3) + tail A B ≤ 3 * K * (A+B)^2 := by
  have hk : (361:ℝ) / 132 ≤ 3 * K := by
    unfold K
    linarith [root_bounds.1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (sq_nonneg (A+B)))
  rw [← sub_nonneg]
  have h : 361 / 132 * (A+B)^2 - (2 * lead A B (2/3) + tail A B) =
      (3*A - 19*B)^2 / 132 := by
    unfold lead tail
    ring
  rw [h]
  positivity

lemma tiny {n : ℕ} (hn : 3 ≤ n) :
    ((n:ℝ)-2) / (n*(n-1)) ≤ 1/6 := by
  rcases hn.eq_or_lt with rfl | h
  · norm_num
  have hd : (4:ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt h
  have hp : (0:ℝ) < n := by linarith
  have hm : (0:ℝ) < n-1 := by linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)-3 by linarith) (sub_nonneg.mpr hd)]

lemma scale {n : ℕ} (hn : 3 ≤ n) {A B U V Q M t : ℝ}
    (ha : 0 < A) (hb : 0 < B) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hq : Q ≤ (U + V) / B) (ht : 0 < t) (ht' : t ≤ 1)
    (hm : M + (U + V) ≤ ((n:ℝ)-1)/2 *
      ((1+t)*((A*Q + V)/2) + (1+t⁻¹)*((B*Q + U)/2)) +
      (A+B)/2 * Q + (((n:ℝ)-2)/(n*(n-1))) * (U+V)) :
    (M + (U+V)) * (2*A*B) ≤ (((n:ℝ)-1)*lead A B t + tail A B) * (U+V) := by
  have hd : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 ≤ ((n:ℝ)-1)/2 := by linarith
  have hti : t ≤ t⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ ht]
    nlinarith
  have hmain : (1+t)*((A*Q + V)/2) + (1+t⁻¹)*((B*Q + U)/2) ≤
      (1+t)*A*((U+V)/B)/2 + (1+t⁻¹)*(U+V) := by
    have h1 := mul_le_mul_of_nonneg_left hq (show 0 ≤ (1+t)*A by positivity)
    have h2 := mul_le_mul_of_nonneg_left ((le_div_iff₀ hb).mp hq)
      (show 0 ≤ 1+t⁻¹ by positivity)
    linarith only [h1, h2, mul_le_mul_of_nonneg_right hti hv]
  have hrest := mul_le_mul_of_nonneg_left hq (show 0 ≤ (A+B)/2 by positivity)
  have hc := mul_le_mul_of_nonneg_right (tiny hn) (add_nonneg hu hv)
  have h := hm.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hmain hp) hrest) hc)
  refine (mul_le_mul_of_nonneg_right h (show 0 ≤ 2*A*B by positivity)).trans_eq ?_
  unfold lead tail
  field_simp
  ring

/-- Use the parameter optimizing the leading term with weight d-3,
    and the parameter controlling the remaining terms with weight 2. -/
lemma combine {d A B P L : ℝ} (hd : 3 ≤ d) (hp : 0 ≤ P)
    (h₁ : L ≤ ((d-1)*lead A B (Real.sqrt 3 - 1) + tail A B) * P)
    (h₂ : L ≤ ((d-1)*lead A B (2/3) + tail A B) * P) :
    L ≤ d * K * (A+B)^2 * P := by
  have h₃ := sub_nonneg.mpr hd
  have hw := add_le_add
    (mul_le_mul_of_nonneg_left h₁ h₃)
    (mul_le_mul_of_nonneg_left h₂ (show (0:ℝ) ≤ 2 by norm_num))
  have hc := add_le_add (mul_le_mul_of_nonneg_left (lead_bound A B) h₃) (tail_bound A B)
  have hcoeff : (d-3)*lead A B (Real.sqrt 3 - 1) +
      (2*lead A B (2/3) + tail A B) ≤ d*K*(A+B)^2 := by
    exact hc.trans_eq (by ring)
  refine (le_of_mul_le_mul_left ?_ (show 0 < d-1 by linarith))
  calc
    (d-1)*L = (d-3)*L + 2*L := by ring
    _ ≤ _ := hw
    _ = (d-1)*(((d-3)*lead A B (Real.sqrt 3 - 1) +
        (2*lead A B (2/3) + tail A B))*P) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoeff hp) (by linarith)

lemma ordered {n : ℕ} (hn : 3 ≤ n) {A B U V Q M : ℝ}
    (ha : 0 < A) (hb : 0 < B) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hba : B ≤ A) (hq : Q ≤ U/B + V/A)
    (hm : ∀ t : ℝ, 0 < t → M + (U + V) ≤ ((n:ℝ)-1)/2 *
      ((1+t)*((A*Q + V)/2) + (1+t⁻¹)*((B*Q + U)/2)) +
      (A+B)/2 * Q + (((n:ℝ)-2)/(n*(n-1))) * (U+V)) :
    M + (U+V) ≤ factor n A B * (U+V) := by
  have hq' : Q ≤ (U+V)/B := by
    rw [add_div]
    exact hq.trans (add_le_add le_rfl (div_le_div_of_nonneg_left hv hb hba))
  have ht : 0 < Real.sqrt 3 - 1 := by linarith [root_bounds.1]
  have ht' : Real.sqrt 3 - 1 ≤ 1 := by linarith [root_bounds.2]
  have hs : (0:ℝ) < 2/3 := by norm_num
  have hs' : (2:ℝ)/3 ≤ 1 := by norm_num
  unfold factor
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 2*A*B)]
  exact combine (by exact_mod_cast hn : (3:ℝ) ≤ n) (add_nonneg hu hv)
    (scale hn ha hb hu hv hq' ht ht' (hm _ ht))
    (scale hn ha hb hu hv hq' hs hs' (hm _ hs))

end ScalarAux

theorem cost_scalar {n : ℕ} (hn : 3 ≤ n) {A B U V Q M : ℝ}
    (ha : 0 < A) (hb : 0 < B) (hu : 0 ≤ U) (hv : 0 ≤ V)
    (hq : Q ≤ U/B + V/A)
    (hm : ∀ t : ℝ, 0 < t → M + (U + V) ≤ ((n:ℝ)-1)/2 *
      ((1+t)*((A*Q + V)/2) + (1+t⁻¹)*((B*Q + U)/2)) +
      (A+B)/2 * Q + (((n:ℝ)-2)/(n*(n-1))) * (U+V)) :
    M + (U+V) ≤ factor n A B * (U+V) := by
  rcases le_total B A with hba | hab
  · exact ScalarAux.ordered hn ha hb hu hv hba hq hm
  · have hf : factor n A B = factor n B A := by
      unfold factor
      rw [add_comm A B, mul_right_comm (2:ℝ) A B]
    rw [hf, add_comm U V]
    refine ScalarAux.ordered (Q := Q) hn hb ha hv hu hab ?_ ?_
    · rw [add_comm (V/A)]
      exact hq
    · intro t ht
      have h := hm t⁻¹ (inv_pos.mpr ht)
      rw [inv_inv, add_comm U V, add_comm A B,
        add_comm ((1+t⁻¹)*((A*Q + V)/2))] at h
      exact h

end HHS
end
end

/-! ## SharpDiag -/
section
/-!
The centered diagonal estimate.  Removing a row and a column potential
from the symmetric tensor leaves a balanced matrix with zero diagonal.
This gives a certificate by its squared Frobenius norm.
-/

noncomputable section
open Finset
namespace HHS.CostAux

variable {n : ℕ}

def symTensor (a x : Vec n) : Mat n := fun i j ↦ a i * x j + x i * a j

lemma symTensor_bal {a x : Vec n} (ha : Centered a) (hx : Centered x) :
    Bal (symTensor a x) := by
  unfold Centered at ha hx
  constructor
  · intro i
    simp only [symTensor, sum_add_distrib, ← mul_sum, ha, hx, mul_zero, add_zero]
  · intro j
    simp only [symTensor, sum_add_distrib, ← sum_mul, ha, hx, zero_mul, add_zero]

lemma symTensor_sq (a x : Vec n) :
    innerM (symTensor a x) (symTensor a x) =
      2 * (sq a * sq x + dot a x ^ 2) := by
  have aux (i j : Fin n) :
      symTensor a x i j * symTensor a x i j =
        a i ^ 2 * x j ^ 2 + x i ^ 2 * a j ^ 2 + 2 * ((a i * x i) * (a j * x j)) := by
    unfold symTensor
    ring
  simp only [innerM, aux, sum_add_distrib, ← mul_sum, ← sum_mul, sq, dot]
  ring

def adjusted (H : Mat n) (c : ℝ) (y z : Vec n) : Mat n :=
  fun i j ↦ c * H i j + y i + y j - if i = j then z i else 0

lemma adjusted_bal {H : Mat n} (hH : Bal H) (c : ℝ) (y z : Vec n)
    (hz : ∀ i, z i = n * y i + ∑ j, y j) : Bal (adjusted H c y z) := by
  constructor
  · intro i
    simp [adjusted, sum_sub_distrib, sum_add_distrib, ← mul_sum, hH.1, hz]
  · intro j
    simp [adjusted, sum_sub_distrib, sum_add_distrib, ← mul_sum, hH.2, hz]
    ring

lemma adjusted_pair {M : Mat n} (hM : Bal M) (H : Mat n) (c : ℝ) (y z : Vec n) :
    innerM M (adjusted H c y z) =
      c * innerM M H - ∑ i, M i i * z i := by
  have row : (∑ i, ∑ j, M i j * y i) = 0 := by
    simp only [← sum_mul, hM.1, zero_mul, sum_const_zero]
  have col : (∑ i, ∑ j, M i j * y j) = 0 := by
    rw [sum_comm]
    simp only [← sum_mul, hM.2, zero_mul, sum_const_zero]
  have diag : (∑ i, ∑ j, M i j * (if i = j then z i else 0)) = ∑ i, M i i * z i := by
    simp [mul_ite]
  have main (i j : Fin n) : M i j * (c * H i j) = c * (M i j * H i j) := by ring
  simp only [innerM, adjusted, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib,
    row, col, diag, add_zero, main, ← mul_sum]

lemma diagonal_certificate {H : Mat n} (hH : Bal H) {c : ℝ} (hc : 0 < c) (y z : Vec n)
    (hz : ∀ i, z i = n * y i + ∑ j, y j)
    (hd : ∀ i, adjusted H c y z i i = 0) :
    (∑ i, H i i * z i) ≤ c * innerM H H := by
  let F := adjusted H c y z
  have hF : Bal F := adjusted_bal hH c y z hz
  have hpos : 0 ≤ innerM F F :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hi : innerM F F = c * innerM F H := by
    change innerM F (adjusted H c y z) = _
    rw [adjusted_pair hF]
    have hzero (i : Fin n) : F i i = 0 := hd i
    simp only [hzero, zero_mul, sum_const_zero, sub_zero]
  rw [hi] at hpos
  have hg : 0 ≤ innerM H F := by
    rw [show innerM H F = innerM F H by simp only [innerM, mul_comm]]
    exact nonneg_of_mul_nonneg_right hpos hc
  rw [show F = adjusted H c y z from rfl, adjusted_pair hH] at hg
  exact sub_nonneg.mp hg

lemma diagonal_bound (hn : 3 ≤ n) {a x : Vec n} (ha : Centered a) (hx : Centered x) :
    (∑ i, (a i * x i) ^ 2) ≤
      ((n : ℝ) - 2) / (2 * n) * (sq a * sq x + dot a x ^ 2) +
        dot a x ^ 2 / (n * ((n : ℝ) - 1)) := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  have hn2 : (0 : ℝ) < n - 2 := by linarith
  let c : ℝ := ((n : ℝ) - 2) * (n - 1)
  let y : Vec n := fun i ↦ 2 * ((n : ℝ) - 1) * (a i * x i) - dot a x
  let z : Vec n := fun i ↦ 2 * (n : ℝ) * (n - 1) * (a i * x i) - 2 * dot a x
  have sy : (∑ i, y i) = ((n : ℝ) - 2) * dot a x := by
    simp only [y, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, dot]
    ring
  have hz (i : Fin n) : z i = n * y i + ∑ j, y j := by
    rw [sy]
    dsimp [y, z]
    ring
  have hd (i : Fin n) : adjusted (symTensor a x) c y z i i = 0 := by
    simp [adjusted, symTensor, c, y, z]
    ring
  have hmul (i : Fin n) : symTensor a x i i * z i =
      4 * (n : ℝ) * (n - 1) * (a i * x i) ^ 2 - 4 * dot a x * (a i * x i) := by
    dsimp [symTensor, z]
    ring
  have cert := diagonal_certificate (symTensor_bal ha hx)
    (show 0 < c from mul_pos hn2 hn1) y z hz hd
  rw [symTensor_sq] at cert
  simp only [hmul, sum_sub_distrib, ← mul_sum, c, dot] at cert
  unfold dot
  field_simp
  simp only [mul_pow] at cert
  linarith only [cert]

end HHS.CostAux
end
end

/-! ## SharpCost -/
section
/-!
The projected gap is a difference of two matrices after subtracting
their column and row means. Applying weighted Young to these two
matrices accounts for the two mean-square corrections exactly.
-/

noncomputable section
open Finset
namespace HHS
namespace CostAux

variable {n : ℕ}

lemma transpose_msq (Z : Mat n) : msq (fun j i ↦ Z i j) = msq Z := by
  unfold msq
  rw [sum_comm]

lemma sum_over (x : Vec n) (d : ℝ) :
    (∑ i, x i / d) = (∑ i, x i) / d := by
  simp only [div_eq_mul_inv, ← sum_mul]

lemma right_diag (hn : 3 ≤ n) {b : Vec n} {Z : Mat n} (hb : Centered b) (hZ : Bal Z) :
    msq (rightM b Z) ≤
      ((n : ℝ) - 2) / (2 * n) * (sq b * msq Z + sq (rightVec b Z)) +
        sq (rightVec b Z) / (n * ((n : ℝ) - 1)) := by
  have h := sum_le_sum (s := univ) fun i _ ↦
    diagonal_bound hn hb (show Centered (Z i) from hZ.1 i)
  simp only [sum_add_distrib, ← mul_sum, sum_over] at h
  exact h

lemma left_diag (hn : 3 ≤ n) {a : Vec n} {Z : Mat n} (ha : Centered a) (hZ : Bal Z) :
    msq (leftM a Z) ≤
      ((n : ℝ) - 2) / (2 * n) * (sq a * msq Z + sq (leftVec a Z)) +
        sq (leftVec a Z) / (n * ((n : ℝ) - 1)) := by
  rw [← transpose_msq (leftM a Z), ← transpose_msq Z]
  exact right_diag hn ha (show Bal (fun j i ↦ Z i j) from ⟨hZ.2, hZ.1⟩)

lemma centered_sq (hn : (0 : ℝ) < n) (x : Vec n) :
    (∑ i, (x i - (∑ k, x k) / n) ^ 2) =
      (∑ i, x i ^ 2) - (∑ k, x k) ^ 2 / n := by
  let m := (∑ k, x k) / n
  have h (i : Fin n) : (x i - m) ^ 2 = x i ^ 2 - x i * (2 * m) + m ^ 2 := by ring
  change (∑ i, (x i - m) ^ 2) = _
  simp only [h, sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp [m]
  field_simp
  ring

def rowPart (b : Vec n) (Z : Mat n) : Mat n :=
  fun i j ↦ b j * Z i j - rightVec b Z i / n

lemma rowPart_sq (hn : (0 : ℝ) < n) (b : Vec n) (Z : Mat n) :
    msq (rowPart b Z) = msq (rightM b Z) - sq (rightVec b Z) / n := by
  have h (i : Fin n) : (∑ j, (rowPart b Z i j) ^ 2) =
      (∑ j, (rightM b Z i j) ^ 2) - (rightVec b Z i) ^ 2 / n :=
    centered_sq hn (fun j ↦ b j * Z i j)
  simp only [msq, h, sum_sub_distrib, sum_over, sq]

lemma weighted_difference {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    (y - x) ^ 2 ≤ (1 + t) * x ^ 2 + (1 + t⁻¹) * y ^ 2 := by
  field_simp
  linarith only [sq_nonneg (t * x + y)]

lemma gap_le (hn : (0 : ℝ) < n) (a b : Vec n) (Z : Mat n) {t : ℝ} (ht : 0 < t) :
    msq (projGap a b Z) ≤
      (1 + t) * (msq (leftM a Z) - sq (leftVec a Z) / n) +
      (1 + t⁻¹) * (msq (rightM b Z) - sq (rightVec b Z) / n) := by
  let Y : Mat n := fun j i ↦ Z i j
  let L : Mat n := fun i j ↦ rowPart a Y j i
  let R := rowPart b Z
  have hL : msq L = msq (leftM a Z) - sq (leftVec a Z) / n := by
    rw [show msq L = msq (rowPart a Y) from transpose_msq (rowPart a Y), rowPart_sq hn]
    rw [← transpose_msq (leftM a Z)]
    rfl
  have hR : msq R = msq (rightM b Z) - sq (rightVec b Z) / n := rowPart_sq hn b Z
  have e (i j : Fin n) : projGap a b Z i j = R i j - L i j := by
    dsimp [projGap, L, R, Y, rowPart, rightVec, leftVec]
    ring
  rw [← hL, ← hR]
  simp only [msq, e, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ weighted_difference ht (L i j) (R i j)

lemma block_cost {N t p q L : ℝ} (hN : 3 ≤ N) (ht : 0 < t) (hq : 0 ≤ q)
    (hL : L ≤ (N - 2) / (2 * N) * (p + q) + q / (N * (N - 1))) :
    N * (N - 1) / (2 * (N - 2)) * ((1 + t) * (L - q / N)) +
        (1 - 1 / N) * p - L + q ≤
      (N - 1) / 2 * ((1 + t) * ((p + q) / 2)) +
        p / 2 + ((N - 2) / (N * (N - 1))) * q := by
  let c := N * (N - 1) / (2 * (N - 2))
  have hn0 : 0 < N := by linarith
  have hn1 : 0 < N - 1 := by linarith
  have hn2 : 0 < N - 2 := by linarith
  have hc : 1 ≤ c := by
    dsimp [c]
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (N - 3 / 2)]
  have hct : 0 ≤ c * (1 + t) - 1 := by nlinarith only [hc, ht]
  calc
    _ = (c * (1 + t) - 1) * L + ((1 - 1 / N) * p + (1 - c * (1 + t) / N) * q) := by
      dsimp [c]
      ring
    _ ≤ (c * (1 + t) - 1) * ((N - 2) / (2 * N) * (p + q) + q / (N * (N - 1))) +
        ((1 - 1 / N) * p + (1 - c * (1 + t) / N) * q) :=
      add_le_add (mul_le_mul_of_nonneg_left hL hct) le_rfl
    _ = (N - 1) / 2 * ((1 + t) * ((p + q) / 2)) +
         p / 2 + ((N - 2) / (N * (N - 1))) * q - t * q / 2 := by
      dsimp [c]
      field_simp
      ring
    _ ≤ _ := sub_le_self _ (by positivity)

end CostAux

theorem cost_le {n : ℕ} (hn : 3 ≤ n) {a b u v : Vec n} {Z : Mat n}
    (ha : Centered a) (hb : Centered b) (hZ : Bal Z)
    (hl : leftVec a Z = v) (hr : rightVec b Z = -u) (t : ℝ) (ht : 0 < t) :
    cost a b Z + (sq u + sq v) ≤
      ((n : ℝ) - 1) / 2 *
        ((1 + t) * ((sq a * msq Z + sq v) / 2) +
          (1 + t⁻¹) * ((sq b * msq Z + sq u) / 2)) +
      (sq a + sq b) / 2 * msq Z +
      (((n : ℝ) - 2) / (n * (n - 1))) * (sq u + sq v) := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  have hn2 : (0 : ℝ) < n - 2 := by linarith
  have hu : 0 ≤ sq u := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hv : 0 ≤ sq v := sum_nonneg fun _ _ ↦ sq_nonneg _
  have neg : sq (-u) = sq u := by simp [sq]
  have hL := CostAux.left_diag hn ha hZ
  have hR := CostAux.right_diag hn hb hZ
  have hgap := CostAux.gap_le hn0 a b Z ht
  rw [hl] at hL
  rw [hr, neg] at hR
  rw [hl, hr, neg] at hgap
  have hleft := CostAux.block_cost h3 ht hv hL
  have hright := CostAux.block_cost h3 (inv_pos.mpr ht) hu hR
  have hc : 0 ≤ (n : ℝ) * (n - 1) / (2 * (n - 2)) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hgap hc
  unfold cost
  linear_combination hmul + hleft + hright

end HHS
end
end

/-! ## SharpBridge -/
section
/-!
# From polynomial observations to the stability constant

The radial identity below is polynomial, including at multiple roots.
For simple output roots we realize any output vector by interpolation.
The derivative of the equation for a moving root identifies the two
lists of observed slopes with the transpose Jacobian.
-/

noncomputable section
open Finset Polynomial FiniteFree
open scoped BigOperators
namespace HHS

variable {n : ℕ}

namespace Bridge

lemma out_euler (a b : Vec n) (x : ℝ) :
    dot (rootMap a b) (obsOut a b (φev x)) =
      x * φev x (derivative (full a b)) - n * φev x (full a b) := by
  have hi (i : Fin n) : x * obsOut a b (φev x) i =
      rootMap a b i * obsOut a b (φev x) i + φev x (full a b) := by
    have h := congrArg (φev x) (factor_at (rootMap a b) i)
    rw [full_eq, φev_eq, eval_mul, eval_sub, eval_X, eval_C, φev_eq] at h
    simp only [obsOut, φev_eq]
    linear_combination h
  rw [← sum_obsOut, mul_sum]
  simp only [hi, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    add_sub_cancel_right, dot]

end Bridge

/-- Euler's identity for arbitrary linear observations, with no simplicity hypothesis. -/
theorem obs_radial (a b : Vec n) (φ : Obs) :
    dot a (obsSlope a b φ) + dot b (obsSlope b a φ) = dot (rootMap a b) (obsOut a b φ) := by
  have hp : (∑ i, a i • slopeP a b i) + (∑ i, b i • slopeP b a i) =
      ∑ i, rootMap a b i • omitRoot (rootMap a b) i := by
    apply Polynomial.funext
    intro x
    simp only [eval_add, eval_finsetSum, eval_smul, smul_eq_mul]
    exact (obs_euler a b x).trans (Bridge.out_euler a b x).symm
  have h := congrArg φ hp
  simp only [map_add, map_sum, map_smul, smul_eq_mul] at h
  exact h

namespace Bridge

/-- Interpolation on the output list. Each cofactor is nonzero at its own root. -/
def interpolate (g f : Vec n) : Obs :=
  ∑ i, (f i / (derivative (rootPoly g)).eval (g i)) • φev (g i)

lemma interpolate_omit {g : Vec n} (hg : Function.Injective g) (f : Vec n) (i : Fin n) :
    interpolate g f (omitRoot g i) = f i := by
  rw [interpolate, LinearMap.sum_apply, sum_eq_single i]
  · have he : (omitRoot g i).eval (g i) = (derivative (rootPoly g)).eval (g i) := by
      simp [omitRoot, eval_prod, eval_derivative_rootPoly]
    rw [LinearMap.smul_apply, smul_eq_mul, φev_eq, he,
      div_mul_cancel₀ _ (eval_derivative_rootPoly_ne_zero hg i)]
  · intro j _ hji
    have hz : (omitRoot g i).eval (g j) = 0 := by
      rw [omitRoot, eval_prod]
      exact prod_eq_zero (mem_erase.2 ⟨hji, mem_univ _⟩) (by simp)
    rw [LinearMap.smul_apply, smul_eq_mul, φev_eq, hz, mul_zero]
  · simp

lemma shift_poly (a : Vec n) (j : Fin n) (t : ℝ) :
    rootPoly (a + t • Pi.single j 1) = rootPoly a - t • omitRoot a j := by
  have ho : omitRoot (a + t • Pi.single j 1) j = omitRoot a j := by
    unfold omitRoot
    apply prod_congr rfl
    intro i hi
    simp [ne_of_mem_erase hi]
  rw [← factor_at (a + t • Pi.single j 1) j, ← factor_at a j, ho]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, map_add,
    smul_eq_C_mul]
  ring

/-- Differentiate the identity F(λ(t)) = t S(λ(t)) for a single moving input. -/
lemma column {a b : Vec n} (hout : SimpleRooted (rootPoly a ⊞[n] rootPoly b))
    (i j : Fin n) :
    (derivative (rootPoly (rootMap a b))).eval (rootMap a b i) *
      jacobian a b (Pi.single j 1, 0) i = (slopeP a b j).eval (rootMap a b i) := by
  let y : ℝ → ℝ := fun t ↦ rootMap (a + t • Pi.single j 1) b i
  have hy : HasDerivAt y (jacobian a b (Pi.single j 1, 0) i) 0 := by
    simpa only [y, smul_zero, add_zero] using
      hasDerivAt_pi.1 (hasDerivAt_rootMap_line hout (Pi.single j 1) 0) i
  have hy0 : y 0 = rootMap a b i := by simp [y]
  have heq (t : ℝ) : (full a b).eval (y t) = t * (slopeP a b j).eval (y t) := by
    have hz : (full (a + t • Pi.single j 1) b).eval (y t) = 0 := by
      rw [← full_eq, eval_rootPoly]
      exact prod_eq_zero (mem_univ i) (sub_self _)
    rw [full, shift_poly, conv_sub_left, conv_smul_left, eval_sub, eval_smul,
      smul_eq_mul, sub_eq_zero] at hz
    exact hz
  have h₁ := ((full a b).hasDerivAt (y 0)).comp 0 hy
  have h₂ := (hasDerivAt_id' (0 : ℝ)).mul (((slopeP a b j).hasDerivAt (y 0)).comp 0 hy)
  have hd := h₁.unique (h₂.congr_of_eventuallyEq (Filter.Eventually.of_forall heq))
  rw [full_eq]
  simpa only [Function.comp_apply, one_mul, zero_mul, add_zero, hy0] using hd

lemma pair_column {a b : Vec n} (hout : SimpleRooted (rootPoly a ⊞[n] rootPoly b))
    (f : Vec n) (j : Fin n) :
    dot f (jacobian a b (Pi.single j 1, 0)) =
      obsSlope a b (interpolate (rootMap a b) f) j := by
  unfold dot obsSlope interpolate
  rw [LinearMap.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply, smul_eq_mul, φev_eq, ← column hout i j, ← mul_assoc,
    div_mul_cancel₀ _ (eval_derivative_rootPoly_ne_zero (strictMono_rootMap hout).injective i)]

lemma pair_left {a b : Vec n} (hout : SimpleRooted (rootPoly a ⊞[n] rootPoly b))
    (f u : Vec n) :
    dot f (jacobian a b (u, 0)) = dot u (obsSlope a b (interpolate (rootMap a b) f)) := by
  have hu : ((u, 0) : Vec n × Vec n) = ∑ j, u j • (Pi.single j 1, (0 : Vec n)) := by
    apply Prod.ext
    · change u = _
      funext i
      simp [Prod.fst_sum, Pi.single_apply, mul_ite]
    · simp [Prod.snd_sum]
  rw [hu, map_sum]
  simp only [dot, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← pair_column hout, dot, mul_sum]
  apply sum_congr rfl
  intro i _
  ring

lemma pair {a b : Vec n} (hout : SimpleRooted (rootPoly a ⊞[n] rootPoly b))
    (f u v : Vec n) :
    dot f (jacobian a b (u, v)) = dot u (obsSlope a b (interpolate (rootMap a b) f)) +
      dot v (obsSlope b a (interpolate (rootMap a b) f)) := by
  have hs : ((u, v) : Vec n × Vec n) = (u, 0) + (0, v) := by simp
  have hadd (x y : Vec n) : dot f (x + y) = dot f x + dot f y := by
    simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]
  rw [hs, map_add, hadd, pair_left hout, jacobian_swap hout 0 v,
    pair_left (show SimpleRooted (rootPoly b ⊞[n] rootPoly a) by rwa [conv_comm]),
    rootMap_comm b a]

lemma balance_inj {a : Vec n} (ha : Function.Injective a) :
    Function.Injective (Fintype.balance a) := by
  intro i j hij
  apply ha
  rw [Fintype.balance_apply, Fintype.balance_apply] at hij
  linarith

/-- Translating the two base points by constants does not change the derivative. -/
lemma balance_velocity {a : Vec n} (ha : Function.Injective a) (b u v : Vec n) :
    jacobian (Fintype.balance a) (Fintype.balance b) (u, v) = jacobian a b (u, v) := by
  have hline := hasDerivAt_rootMap_line (simpleRooted_conv_of_injective_left ha b) u v
  have hcenter := hasDerivAt_rootMap_line
    (simpleRooted_conv_of_injective_left (balance_inj ha) (Fintype.balance b)) u v
  apply hcenter.unique
  refine (hline.add_const (fun _ ↦ -(𝔼 i, b i) + -(𝔼 i, a i))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_)
  have h (x y : Vec n) :
      Fintype.balance x + t • y = fun i ↦ (x + t • y) i + -(𝔼 j, x j) := by
    funext i
    simp only [Pi.add_apply, Fintype.balance_apply]
    ring
  dsimp only
  rw [h a u, h b v, rootMap_add_const, rootMap_comm (a + t • u), rootMap_add_const,
    rootMap_comm (b + t • v)]
  funext i
  exact add_assoc _ _ _

lemma sq_nonneg_vec (x : Vec n) : 0 ≤ sq x := sum_nonneg fun _ _ ↦ sq_nonneg _

lemma dot_self (x : Vec n) : dot x x = sq x := by simp only [dot, sq, pow_two]

lemma dot_symm (x y : Vec n) : dot x y = dot y x := by
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

lemma shift_dot (x y z : Vec n) (e : ℝ) :
    dot (y - e • x) z = dot y z - e * dot x z := by
  simp only [dot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc,
    sum_sub_distrib, ← mul_sum]

lemma shift_sq (x y : Vec n) (e : ℝ) :
    sq (y - e • x) = sq y - 2 * e * dot x y + e ^ 2 * sq x := by
  simp only [sq, dot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sum,
    ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

/-- Take the component perpendicular to the base points in both spaces.
The dual estimate on the output complement gives the primal estimate on
the input complement by Cauchy--Schwarz. -/
lemma transfer {a b g w u v : Vec n} {r : ℝ}
    (hr : r ≤ 1) (hg : Centered g) (hw : Centered w) (hg' : 0 < sq g)
    (hm : sq g = sq a + sq b) (hp : dot g w = dot a u + dot b v)
    (htest : ∀ f : Vec n, Centered f → dot g f = 0 →
      ∃ x y : Vec n, dot f w = dot u x + dot v y ∧ dot a x + dot b y = 0 ∧
        sq x + sq y ≤ (1 - r) * sq f) :
    r * (sq u + sq v - (dot a u + dot b v) ^ 2 / (sq a + sq b)) ≤
      sq u + sq v - sq w := by
  let e := dot g w / sq g
  let f := w - e • g
  let p := u - e • a
  let q := v - e • b
  have hf : Centered f := by
    unfold Centered at hg hw ⊢
    simp only [f, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum,
      hw, hg, mul_zero, sub_zero]
  have hf0 : dot g f = 0 := by
    rw [dot_symm g f, shift_dot, dot_symm w g, dot_self, div_mul_cancel₀ _ hg'.ne', sub_self]
  have hf2 : sq f = sq w - dot g w ^ 2 / sq g := by
    rw [shift_sq]
    dsimp [e]
    field_simp
    ring
  have hf' : dot f w = sq f := by
    rw [shift_dot, dot_self, hf2]
    dsimp [e]
    ring
  have hpq : sq p + sq q = sq u + sq v - dot g w ^ 2 / sq g := by
    calc
      sq p + sq q =
          sq u + sq v - 2 * e * (dot a u + dot b v) + e ^ 2 * (sq a + sq b) := by
        rw [shift_sq, shift_sq]
        ring
      _ = _ := by
        rw [← hp, ← hm]
        dsimp [e]
        field_simp
        ring
  obtain ⟨x, y, hfw, hxy, hd⟩ := htest f hf hf0
  have he : dot p x + dot q y = sq f := by
    rw [shift_dot, shift_dot, ← hf']
    linear_combination -hfw - e * hxy
  have hcs : (dot p x + dot q y) ^ 2 ≤ (sq p + sq q) * (sq x + sq y) :=
    sum_mul_add_sum_mul_sq_le univ univ p x q y
  rw [he] at hcs
  have hnn := add_nonneg (sq_nonneg_vec p) (sq_nonneg_vec q)
  have hbound : sq f ≤ (sq p + sq q) * (1 - r) := by
    rcases eq_or_lt_of_le (sq_nonneg_vec f) with hz | hz
    · exact hz ▸ mul_nonneg hnn (sub_nonneg.mpr hr)
    · apply le_of_mul_le_mul_right _ hz
      rw [← pow_two, mul_assoc]
      exact hcs.trans (mul_le_mul_of_nonneg_left hd hnn)
  rw [hf2, hpq, hp, hm] at hbound
  linarith only [hbound]

lemma coeff_le {n : ℕ} (hn : 3 ≤ n) {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    sharp n * (4 * A * B / (A + B)^2) ≤ 1 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : sharp n ≤ 1 := by
    rw [sharp, div_le_iff₀ (by linarith : (0 : ℝ) < n)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 4 * A * B / (A + B)^2)).trans ?_
  rw [one_mul, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (A - B)]

lemma variance_ratio (hn : 3 ≤ n) (a b : Vec n) :
    4 * sq (Fintype.balance a) * sq (Fintype.balance b) /
      (sq (Fintype.balance a) + sq (Fintype.balance b)) ^ 2 =
    4 * variance a * variance b / (variance a + variance b) ^ 2 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold sq
  rw [sum_sq_balance, sum_sq_balance, ← mul_add, mul_pow]
  rw [show 4 * ((n : ℝ) * variance a) * ((n : ℝ) * variance b) =
      (n : ℝ)^2 * (4 * variance a * variance b) by ring,
    mul_div_mul_left _ _ (pow_ne_zero _ hn')]

end Bridge

theorem sharp_of_dual {n : ℕ} (hn : 3 ≤ n)
    (hdual : ∀ (a b : Vec n) (φ : Obs), Centered a → Centered b →
      0 < sq a → 0 < sq b → Centered (obsOut a b φ) →
      dot (rootMap a b) (obsOut a b φ) = 0 →
      sq (obsSlope a b φ) + sq (obsSlope b a φ) ≤
        (1 - (sharp n) * (4 * sq a * sq b / (sq a + sq b)^2)) * sq (obsOut a b φ)) :
    FiniteFree.IsStabilityConstant n (sharp n) := by
  intro α β hα hβ u v huv
  obtain ⟨hu, hv⟩ := mem_separatelyCentered.1 huv
  let a := Fintype.balance α
  let b := Fintype.balance β
  let g := rootMap a b
  let w := jacobian α β (u, v)
  have hout := simpleRooted_conv_of_injective_left hα β
  have hcenter := simpleRooted_conv_of_injective_left (Bridge.balance_inj hα) b
  have ha : 0 < sq a := sum_sq_balance_pos hα (by omega)
  have hb : 0 < sq b := sum_sq_balance_pos hβ (by omega)
  have hge : g = Fintype.balance (rootMap α β) := rootMap_balance α β
  have hg : Centered g := by rw [hge]; exact Fintype.sum_balance _
  have hw : Centered w := by
    unfold Centered w
    rw [sum_jacobian hout, hu, hv, add_zero]
  have hm : sq g = sq a + sq b := by
    rw [hge]
    exact sum_sq_balance_sortedRoots_conv α β (realRooted_rootPoly_conv α β)
  have hp : dot g w = dot a u + dot b v := by
    rw [hge]
    exact sum_mul_balance_jacobian hout hu hv
  have hg' : 0 < sq g := by rw [hm]; exact add_pos ha hb
  have hμ : (𝔼 i, u i) = 0 := by rw [Fintype.expect_eq_sum_div_card, hu, zero_div]
  rw [← Bridge.variance_ratio hn, sqDistSplitLocus_eq huv, defect, hμ]
  simp only [zero_mul, mul_zero, add_zero]
  apply Bridge.transfer (Bridge.coeff_le hn ha hb) hg hw hg' hm hp
  intro f hf hf0
  let φ := Bridge.interpolate g f
  have hfout : obsOut a b φ = f :=
    funext (Bridge.interpolate_omit (strictMono_rootMap hcenter).injective f)
  refine ⟨obsSlope a b φ, obsSlope b a φ, ?_, ?_, ?_⟩
  · rw [show w = jacobian a b (u, v) from (Bridge.balance_velocity hα β u v).symm]
    exact Bridge.pair hcenter f u v
  · rw [obs_radial, hfout]
    exact hf0
  · have hd := hdual a b φ (Fintype.sum_balance α) (Fintype.sum_balance β) ha hb
      (by rw [hfout]; exact hf) (by rw [hfout]; exact hf0)
    rwa [hfout] at hd

end HHS
end
end

/-! ## SharpStability -/
section
/-!
# Degree-sharp lower estimate for the finite free root Jacobian

The final theorem has the unmodified FiniteFree.IsStabilityConstant target.
The polynomial dual estimate does not assume simplicity.
-/
noncomputable section
open Finset FiniteFree
namespace HHS

variable {n : ℕ}

theorem sharp_pos (hn : 3 ≤ n) : 0 < sharp n := by
  have h : 0 < 4-2*Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  unfold sharp
  exact div_pos h (by positivity)

theorem factor_gt_one (hn : 3 ≤ n) {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    1 < factor n A B := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hK : 1/2 ≤ K := by unfold K; linarith [Real.sqrt_nonneg 3]
  have hnk : 3/2 ≤ (n:ℝ)*K := by nlinarith
  unfold factor
  rw [lt_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hnk (sq_nonneg (A+B)),
    sq_nonneg (A-B), mul_pos ha hb]

theorem factor_cancel (hn : 3 ≤ n) {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    factor n A B * (sharp n * (4*A*B/(A+B)^2)) = 1 := by
  unfold factor K sharp
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn' : (n:ℝ) ≠ 0 := by positivity
  field_simp
  nlinarith

private lemma optimize {c q N M F : ℝ} (hc : 1 < c) (hq : c*q = 1)
    (cost_le : M + N ≤ c * N)
    (mix : ∀ t : ℝ, 2*t*N ≤ t^2*(F-N)+M) :
    N ≤ (1-q)*F := by
  have h := mix (c-1)
  have he : (c-1)*(c*N-(c-1)*F) ≤ 0 := by linarith only [h,cost_le]
  have h₁ : c*N ≤ (c-1)*F := by
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right he (by linarith : 0 < c-1))
  apply le_of_mul_le_mul_left _ (show 0 < c by linarith)
  rwa [← mul_assoc, mul_sub, mul_one, hq]

theorem sharp_dual (hn : 3 ≤ n)
    (a b : Vec n) (φ : Obs) (ha : Centered a) (hb : Centered b)
    (ha' : 0 < sq a) (hb' : 0 < sq b) (hf : Centered (obsOut a b φ))
    (ht : dot (rootMap a b) (obsOut a b φ) = 0) :
    sq (obsSlope a b φ) + sq (obsSlope b a φ) ≤
      (1 - sharp n * (4 * sq a * sq b / (sq a + sq b)^2)) * sq (obsOut a b φ) := by
  obtain ⟨hu,hv⟩ := obs_means a b φ hf
  rw [← obs_radial] at ht
  obtain ⟨Z, hz, hL, hR, hnorm, hpair⟩ := exists_test hn ha hb hu hv ha' hb' ht
  have pos (u : Vec n) : 0 ≤ sq u := sum_nonneg fun _ _ ↦ sq_nonneg _
  have bound := cost_scalar hn ha' hb' (pos _) (pos _) hnorm (cost_le hn ha hb hz hL hR)
  refine optimize (factor_gt_one hn ha' hb') (factor_cancel hn ha' hb') bound ?_
  intro t
  have h := mixed_bound hn ha hb φ hf Z hz t
  rw [hpair] at h
  exact h

/-- Conjecture 8.1, with coefficient (4 - 2 sqrt 3)/n. -/
theorem isStabilityConstant (hn : 3 ≤ n) : IsStabilityConstant n (sharp n) :=
  sharp_of_dual hn (sharp_dual hn)

theorem stabilityConjecture (hn : 3 ≤ n) : FiniteFree.StabilityConjecture n :=
  ⟨sharp n, sharp_pos hn, isStabilityConstant hn⟩

end HHS
end
end

/-! ## Fisher -/
section
/-!
# Fisher information and the stability remainder in Stam's inequality

The constants here are those of `FiniteFree.IsStabilityConstant`. The Fisher
normalization is 4/(n(n-1)²), and V is the sum of the two population variances.
For q = variance a / V, the variance factor 4 (variance a) (variance b) / V²
is exactly 4 q (1-q). The score calculation works for every real weight.

The hypotheses on simplicity and degree imply strict positivity of both
variances and Fisher informations. The terms Q - 1/V and 1 - H/V are
nonnegative independently of the stability constant. For c ≥ 0 this makes
both remainders nonnegative.
-/

open Finset FiniteFree
open scoped BigOperators

namespace HH

variable {n : ℕ} {a b : Fin n → ℝ} {c : ℝ}

namespace Fisher

/-- The factor multiplying the squared norm of a score in `fisherInfo`. -/
noncomputable def scale (n : ℕ) : ℝ := 4 / ((n : ℝ) * ((n : ℝ) - 1)^2)

lemma variance_pos (hn : 2 ≤ n) (ha : Function.Injective a) : 0 < variance a := by
  have h := sum_sq_balance_pos ha hn
  rw [sum_sq_balance] at h
  exact pos_of_mul_pos_right h (Nat.cast_nonneg _)

lemma variance_weight (hn : 2 ≤ n) (ha : Function.Injective a) (hb : Function.Injective b) :
    4 * variance a * variance b / (variance a + variance b)^2 =
      4 * (variance a / (variance a + variance b)) *
        (1 - variance a / (variance a + variance b)) := by
  have hV := add_pos (variance_pos hn ha) (variance_pos hn hb)
  field_simp
  ring

lemma variance_weight_pos (hn : 2 ≤ n) (ha : Function.Injective a)
    (hb : Function.Injective b) :
    0 < 4 * variance a * variance b / (variance a + variance b)^2 := by
  have hA := variance_pos hn ha
  have hB := variance_pos hn hb
  positivity

lemma scaled_radial (hn : 2 ≤ n) {V : ℝ} (hV : 0 < V) :
    scale n * ((n.choose 2 : ℝ)^2 / ((n : ℝ) * V)) = 1 / V := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hn₁ : 0 < (n : ℝ) - 1 := by linarith
  rw [scale, Nat.cast_choose_two]
  field_simp
  ring

lemma scaled_speed (a b : Fin n → ℝ) (t : ℝ) :
    scale n * ((∑ i, (t • score a) i ^ 2) + ∑ i, ((1-t) • score b) i ^ 2) =
      t^2 * fisherInfo a + (1-t)^2 * fisherInfo b := by
  simp only [scale, fisherInfo, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
  ring

/-- The minimizing weight is strictly between zero and one. Completing the
square gives the exact excess over the minimum. -/
lemma optimum {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    let H := A⁻¹ + B⁻¹
    let t := A⁻¹ / H
    0 < H ∧ 0 < t ∧ t < 1 ∧ H * (t^2 * A + (1-t)^2 * B) = 1 ∧
      ∀ s : ℝ, s^2 * A + (1-s)^2 * B - (t^2 * A + (1-t)^2 * B) =
        (A + B) * (s - t)^2 := by
  have hH : 0 < A⁻¹ + B⁻¹ := by positivity
  have hsum := add_pos hA hB
  have ht : A⁻¹ / (A⁻¹ + B⁻¹) = B / (A + B) := by
    field_simp
    ring
  dsimp only
  rw [ht]
  refine ⟨hH, div_pos hB hsum, (div_lt_one hsum).mpr (by linarith), ?_, ?_⟩
  · field_simp
    ring
  · intro s
    field_simp
    ring

lemma radial_pairing (ha : Function.Injective a) (s : ℝ) :
    ∑ i, Fintype.balance a i * (s • score a) i = s * (n.choose 2 : ℝ) := by
  rw [← inner_balance_score ha, Finset.mul_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- For complementary weights the radial pairing is independent of the weight. -/
lemma scaled_distance (hn : 2 ≤ n) (ha : Function.Injective a)
    (hb : Function.Injective b) (t : ℝ) :
    scale n * sqDistSplitLocus a b (t • score a, (1-t) • score b) =
      t^2 * fisherInfo a + (1-t)^2 * fisherInfo b - 1 / (variance a + variance b) := by
  have hw := score_mem_separatelyCentered t (1-t) a b
  have hV := add_pos (variance_pos hn ha) (variance_pos hn hb)
  rw [sqDistSplitLocus_eq hw, mul_sub, scaled_speed, radial_pairing ha, radial_pairing hb,
    ← add_mul, show t + (1-t) = 1 by ring, one_mul, sum_sq_balance, sum_sq_balance,
    ← mul_add, scaled_radial hn hV]

lemma scaled_defect (ha : Function.Injective a) (hb : Function.Injective b) (t : ℝ) :
    scale n * defect a b (t • score a) ((1-t) • score b) =
      t^2 * fisherInfo a + (1-t)^2 * fisherInfo b - fisherInfo (rootMap a b) := by
  have hu : ∑ i, (t • score a) i = 0 :=
    (mem_separatelyCentered.1 (score_mem_separatelyCentered t (1-t) a b)).1
  have hmean : (𝔼 i, (t • score a) i) = 0 := by
    rw [Fintype.expect_eq_sum_div_card, hu, zero_div]
  rw [defect, hmean, mul_zero, zero_mul, add_zero, jacobian_score ha hb, show t + (1-t) = 1 by ring,
    one_smul, mul_sub, scaled_speed]
  rfl

lemma distance_nonneg (a b u v : Fin n → ℝ) :
    0 ≤ sqDistSplitLocus a b (u, v) := by
  have : Nonempty (splitLocus a b) := ⟨0⟩
  unfold sqDistSplitLocus
  refine le_ciInf ?_
  intro z
  exact add_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (sum_nonneg (fun _ _ => sq_nonneg _))

end Fisher

/-- The weighted Fisher information dominates reciprocal total variance. -/
theorem weighted_fisher_lower (hn : 2 ≤ n)
    (ha : Function.Injective a) (hb : Function.Injective b) (t : ℝ) :
    1 / (variance a + variance b) ≤ t^2 * fisherInfo a + (1-t)^2 * fisherInfo b := by
  apply sub_nonneg.mp
  rw [← Fisher.scaled_distance hn ha hb t]
  exact mul_nonneg (fisherInfo_const_pos hn).le (Fisher.distance_nonneg _ _ _ _)

/-- The weighted Fisher information inequality with stability remainder. -/
theorem weighted_fisher (hn : 2 ≤ n) (hc : FiniteFree.IsStabilityConstant n c)
    (ha : Function.Injective a) (hb : Function.Injective b) (t : ℝ) :
    c * (4 * variance a * variance b / (variance a + variance b)^2) *
      (t^2 * fisherInfo a + (1-t)^2 * fisherInfo b - 1 / (variance a + variance b)) ≤
      t^2 * fisherInfo a + (1-t)^2 * fisherInfo b - fisherInfo (rootMap a b) := by
  have hw := score_mem_separatelyCentered t (1-t) a b
  rw [← Fisher.scaled_distance hn ha hb t, ← Fisher.scaled_defect ha hb t, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hc a b ha hb _ _ hw) (fisherInfo_const_pos hn).le

/-- Normalized reciprocal Fisher weights minimize the weighted information.
The last identity describes the excess at every other weight. -/
theorem stam_optimizer (hn : 2 ≤ n)
    (ha : Function.Injective a) (hb : Function.Injective b) :
    let H := invFisher a + invFisher b
    let t := invFisher a / H
    0 < H ∧ 0 < t ∧ t < 1 ∧ H * (t^2 * fisherInfo a + (1-t)^2 * fisherInfo b) = 1 ∧
      ∀ s : ℝ, s^2 * fisherInfo a + (1-s)^2 * fisherInfo b -
        (t^2 * fisherInfo a + (1-t)^2 * fisherInfo b) =
          (fisherInfo a + fisherInfo b) * (s - t)^2 := by
  rw [invFisher_of_injective ha, invFisher_of_injective hb]
  exact Fisher.optimum (fisherInfo_pos ha hn) (fisherInfo_pos hb hn)

/-- The optimized remainder 1 - H/V is nonnegative for simple inputs. -/
theorem stam_remainder_nonneg (hn : 2 ≤ n)
    (ha : Function.Injective a) (hb : Function.Injective b) :
    0 ≤ 1 - (invFisher a + invFisher b) / (variance a + variance b) := by
  obtain ⟨hH, _, _, hopt, _⟩ := stam_optimizer hn ha hb
  have h := mul_le_mul_of_nonneg_left
    (weighted_fisher_lower hn ha hb (invFisher a / (invFisher a + invFisher b))) hH.le
  rw [hopt, ← mul_div_assoc (invFisher a + invFisher b) 1, mul_one] at h
  exact sub_nonneg.mpr h

theorem invFisher_sum_le_variance (hn : 2 ≤ n)
    (ha : Function.Injective a) (hb : Function.Injective b) :
    invFisher a + invFisher b ≤ variance a + variance b := by
  have hV := add_pos (Fisher.variance_pos hn ha) (Fisher.variance_pos hn hb)
  exact (div_le_one hV).mp (sub_nonneg.mp (stam_remainder_nonneg hn ha hb))

/-- Equation (101) with H = 1/Φ(a) + 1/Φ(b) and V = Var(a) + Var(b). -/
theorem stam_101 (hn : 2 ≤ n) (hc : FiniteFree.IsStabilityConstant n c)
    (ha : Function.Injective a) (hb : Function.Injective b) :
    c * (4 * variance a * variance b / (variance a + variance b)^2) *
      (1 - (invFisher a + invFisher b) / (variance a + variance b)) ≤
      1 - (invFisher a + invFisher b) * fisherInfo (rootMap a b) := by
  obtain ⟨hH, _, _, hopt, _⟩ := stam_optimizer hn ha hb
  have h := mul_le_mul_of_nonneg_left
    (weighted_fisher hn hc ha hb (invFisher a / (invFisher a + invFisher b))) hH.le
  rw [mul_left_comm, mul_sub (invFisher a + invFisher b), mul_sub (invFisher a + invFisher b),
    hopt, ← mul_div_assoc (invFisher a + invFisher b) 1, mul_one] at h
  exact h

#print axioms weighted_fisher
#print axioms weighted_fisher_lower
#print axioms stam_remainder_nonneg
#print axioms stam_101

end HH
end

/-! ## SharpConsequences -/
section
/-!
# Unconditional Fisher and Stam inequalities

The weights in the first theorem can be arbitrary real numbers.
The second theorem specializes the first one at the optimal weight.
-/

open FiniteFree
namespace HHS
variable {n : ℕ} {a b : Fin n → ℝ}

theorem fisher_stability (hn : 3 ≤ n)
    (ha : Function.Injective a) (hb : Function.Injective b) (t : ℝ) :
    sharp n * (4 * variance a * variance b / (variance a + variance b)^2) *
      (t^2 * fisherInfo a + (1-t)^2 * fisherInfo b - 1 / (variance a + variance b)) ≤
      t^2 * fisherInfo a + (1-t)^2 * fisherInfo b - fisherInfo (rootMap a b) :=
  HH.weighted_fisher (by omega) (isStabilityConstant hn) ha hb t

theorem stam_stability (hn : 3 ≤ n)
    (ha : Function.Injective a) (hb : Function.Injective b) :
    sharp n * (4 * variance a * variance b / (variance a + variance b)^2) *
      (1 - (invFisher a + invFisher b) / (variance a + variance b)) ≤
      1 - (invFisher a + invFisher b) * fisherInfo (rootMap a b) :=
  HH.stam_101 (by omega) (isStabilityConstant hn) ha hb

#print axioms HHS.fisher_stability
#print axioms HHS.stam_stability

end HHS
end

/-! ## SharpAudit -/
section
/-! Exact type checks against the existing upstream definition. -/
open FiniteFree

example (n : ℕ) (hn : 3 ≤ n) : FiniteFree.IsStabilityConstant n ((4 - 2 * Real.sqrt 3) / n) :=
  HHS.isStabilityConstant hn

example (n : ℕ) (hn : 3 ≤ n) : 0 < (4 - 2 * Real.sqrt 3) / (n:ℝ) := HHS.sharp_pos hn
example (n : ℕ) (hn : 3 ≤ n) : FiniteFree.StabilityConjecture n := HHS.stabilityConjecture hn

#print FiniteFree.StabilityConjecture
#print FiniteFree.IsStabilityConstant
#print HHS.sharp
#check @HHS.energy_eq
#check @HHS.sharp_dual
#check @HHS.isStabilityConstant
#check @HHS.stabilityConjecture
#check @HHS.fisher_stability
#check @HHS.stam_stability
#print axioms HHS.sharp_pos
#print axioms HHS.energy_eq
#print axioms HHS.isStabilityConstant
#print axioms HHS.stabilityConjecture
#print axioms HHS.fisher_stability
#print axioms HHS.stam_stability
end
