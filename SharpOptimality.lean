import SharpStability

/-! # A matching obstruction, the greatest constants and their limit -/

/-! ## PeakDefs -/
section
/-! Sparse test for the best common coefficient. -/
noncomputable section
open Finset Polynomial FiniteFree
namespace HHS

variable {n : ℕ}

def dualLoss (a b : Vec n) (φ : Obs) : ℝ :=
  sq (obsOut a b φ) - sq (obsSlope a b φ) - sq (obsSlope b a φ)
    + (∑ s,obsOut a b φ s)^2 / n

def len0 (a : Vec n) : ℝ := sq (Fintype.balance a)

def contrast (a b : Vec n) (φ : Obs) (i j : Fin n) : ℝ :=
  (b i-b j) * (obsSlope a b φ i - obsSlope a b φ j)
    - (a i-a j) * (obsSlope b a φ i - obsSlope b a φ j)

def twoCoeff (k l : ℕ) (t : ℝ) : Obs := lcoeff ℝ k - t • lcoeff ℝ l

@[simp] lemma twoCoeff_apply (k l : ℕ) (t : ℝ) (p : ℝ[X]) :
    twoCoeff k l t p = p.coeff k - t * p.coeff l := by
  simp [twoCoeff]

def spike (m : ℕ) (x y : ℝ) : Vec (m+4) :=
  Fin.cons x (Fin.cons y (fun _ ↦ 0))
def witness (m : ℕ) (t : ℝ) : Obs := twoCoeff m (m+1) t
def coefW (N t x y : ℝ) : ℝ :=
  (x-y)*((1-x-y)*t*((N-2)/N) - x*y*((N-2)*(N-3)/(N*(N-1))))
def capW (N t x y h : ℝ) : ℝ :=
  2 * (N-2)/(N^2*(N-1)) * ((x-y)^2*t^2 + (x^2+y^2)*(t^2+(N-3)*h^2))

end HHS
end
end

/-! ## PeakEnergy -/
section
/-! The ordinary kernel controls the dual loss from above as well as below. -/
noncomputable section
open Finset Polynomial FiniteFree
namespace HHS
namespace PeakAux
variable {n d : ℕ}

lemma shift_sq (u : Vec n) (m : ℝ) (hu : ∑ i, u i = n*m) :
    sq (shiftV u m) = sq u - n*m^2 := by
  have h i : (u i - m)^2 = u i^2 - 2*m*u i + m^2 := by ring
  simp only [sq, shiftV, h, sum_add_distrib, sum_sub_distrib, ← mul_sum, hu,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma es_interaction (hn : 0 < n) (a b : Vec n) (φ : Obs) :
    edot (diff (obsH a b φ)) (diff (obsH a b φ)) =
      4*(n:ℝ)^2 * (msq (obsH a b φ) -
        n*(sq (obsSlope a b φ)+sq (obsSlope b a φ)) + (∑ i, obsOut a b φ i)^2) := by
  let m := φ (derivative (full a b))/n
  have hm : φ (derivative (full a b)) = n*m := (mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)).symm
  have hu : ∑ i, obsSlope a b φ i = n*m := by rw [sum_obsSlope, hm]
  have hv : ∑ i, obsSlope b a φ i = n*m := by rw [sum_obsSlope, full_swap a b, hm]
  let r := residual (obsH a b φ) (obsSlope a b φ) (obsSlope b a φ) m
  have hz : Bal r := residual_bal (sum_obsH a b φ) (sum_obsH_col a b φ) hu hv
  have er : diff r = diff (obsH a b φ) := by
    funext i k j l
    unfold r diff dd residual
    ring
  have h := decomp_residual (sum_obsH a b φ) (sum_obsH_col a b φ) hu hv
  rw [shift_sq _ _ hu, shift_sq _ _ hv] at h
  rw [← er, es_diff _ _ hz, innerM_self, h, sum_obsOut, hm]
  unfold r
  ring

lemma exact_loss (a b : Vec (d+2)) (φ : Obs) :
    4*((d+2:ℕ):ℝ)^2 * dualLoss a b φ =
      es (edgeG a b φ φ) + 1/((d+2:ℕ):ℝ)*edot (diff (obsH a b φ)) (diff (obsH a b φ)) := by
  rw [dualLoss, energy_eq, es_interaction (by omega)]
  field_simp
  ring

lemma sum_sq_bound (x : Vec d) :
    (∑ i, x i)^2 ≤ ((d+2:ℕ):ℝ) * dot x x := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin d ↦ (1:ℝ)) x
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  rw [Bridge.dot_self]
  push_cast
  have hx := Bridge.sq_nonneg_vec x
  unfold sq at hx ⊢
  linarith only [h,hx]

lemma edge_dom (a b : Vec (d+2)) (φ : Obs) (i k j l : Fin (d+2)) :
    diff (obsH a b φ) i k j l * diff (obsH a b φ) i k j l ≤
      ((d+2:ℕ):ℝ) * edgeG a b φ φ i k j l := by
  unfold diff
  rw [edgeG_eq, edgeH_eq, ← sum_obsOut, ← pow_two, mul_pow, mul_left_comm ((d+2:ℕ):ℝ)]
  exact mul_le_mul_of_nonneg_left (sum_sq_bound _) (sq_nonneg _)

theorem bound_loss (a b : Vec (d+2)) (φ : Obs) :
    2*((d+2:ℕ):ℝ)^2 * dualLoss a b φ ≤ es (edgeG a b φ φ) := by
  have h : edot (diff (obsH a b φ)) (diff (obsH a b φ)) ≤
      ((d+2:ℕ):ℝ)*es (edgeG a b φ φ) := by
    rw [← es_mul]
    exact es_le (edge_dom a b φ)
  have hn : (0:ℝ) < (d+2:ℕ) := by positivity
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 1/((d+2:ℕ):ℝ) by positivity)
  rw [← mul_assoc, one_div, inv_mul_cancel₀ hn.ne', one_mul] at h'
  have E := exact_loss a b φ
  rw [one_div] at E
  linarith only [E,h']

end PeakAux
end HHS
end
end

/-! ## PeakValues -/
section
/-! A two-coefficient functional on a sparse input. -/
noncomputable section
open Finset Polynomial FiniteFree
namespace HHS
namespace PeakAux

variable {m : ℕ}

lemma spike_sum (m : ℕ) (x y : ℝ) (f : ℝ → ℝ) :
    (∑ i, f (spike m x y i)) = f x + f y + ((m+2:ℕ):ℝ) * f 0 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [spike, Fin.cons_zero, Fin.cons_succ, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

lemma spike_total (m : ℕ) (x y : ℝ) :
    ∑ i, spike m x y i = x+y := by
  simpa only [mul_zero,add_zero] using spike_sum m x y (fun u ↦ u)

lemma spike_sq (m : ℕ) (x y : ℝ) :
    sq (spike m x y) = x^2+y^2 := by
  unfold sq
  rw [spike_sum m x y (fun u ↦ u ^ 2)]
  ring

lemma spike_pair (m : ℕ) (x y : ℝ) (f : ℝ → ℝ → ℝ)
    (h : ∀ u v, f u v = f v u) (h0 : ∀ u, f u u = 0) :
    (∑ i, ∑ j, f (spike m x y i) (spike m x y j)) =
      2 * (f x y + ((m+2:ℕ):ℝ) * (f x 0 + f y 0)) := by
  rw [spike_sum m x y (fun u ↦ ∑ j, f u (spike m x y j)),
    spike_sum m x y (f x), spike_sum m x y (f y), spike_sum m x y (f 0),
    h0, h0, h0, h 0 x, h 0 y, h y x]
  ring

lemma binary (i : Fin (m+4)) :
    spike m 1 0 i = 0 ∨ spike m 1 0 i = 1 := by
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simp [spike]
  · refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [spike]

lemma binary_short {j l : Fin (m+4)} {q : Vec (m+2)}
    (h : Drops (spike m 1 0) j l q)
    (hne : spike m 1 0 j ≠ spike m 1 0 l) : (∑ i,q i) = 0 ∧ sq q = 0 := by
  rw [h.sum,h.norm,spike_total,spike_sq]
  rcases binary j with hj | hj <;> rcases binary l with hl | hl <;>
    rw [hj,hl] at hne ⊢ <;> (first | exact (hne rfl).elim | norm_num)

lemma out_sq (p q : Vec (m+2)) (hs : (∑ i,q i) = 0) (hq : sq q = 0) :
    sq (rootMap p q) = sq p := by
  have h := sum_sq_sortedRoots_conv p q (realRooted_rootPoly_conv p q)
  unfold sq at hq
  rw [hq, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hs] at h
  simp only [zero_div, mul_zero, add_zero] at h
  exact h

lemma witness_entry (t : ℝ) (g : Vec (m+2)) (i : Fin (m+2)) :
    witness m t (omitRoot g i) = g i - (t + ∑ j,g j) := by
  rw [witness, twoCoeff_apply, omit_succ, coeff_rootPoly_succ, coeff_rootPoly_self]
  rw [Fin.sum_univ_succAbove g i]
  simp only [Function.comp_apply]
  ring

def polyV (d t S A : ℝ) : ℝ := A - 2*(t+S)*S + d*(t+S)^2

lemma witness_norm (t : ℝ) (p q : Vec (m+2)) (hs : (∑ i,q i) = 0) (hq : sq q = 0) :
    dot (obsOut p q (witness m t)) (obsOut p q (witness m t)) =
      polyV ((m+2:ℕ):ℝ) t (∑ i,p i) (sq p) := by
  rw [Bridge.dot_self]
  have e (i : Fin (m+2)) :
      obsOut p q (witness m t) i ^ 2 = rootMap p q i ^2 -
        2*(t+∑ i,p i)*rootMap p q i + (t+∑ i,p i)^2 := by
    rw [obsOut, witness_entry, sum_rootMap, hs]
    ring
  unfold sq
  simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, sum_rootMap, hs, add_zero]
  have h := out_sq p q hs hq
  unfold sq at h
  rw [h]
  rfl

end PeakAux
end HHS
end
end

/-! ## PeakSparse -/
section
noncomputable section
open Finset Polynomial FiniteFree
namespace HHS
namespace PeakAux

variable {m : ℕ}
def weightP (d t x y u v : ℝ) : ℝ :=
  (u-v)^2 * polyV d t (x+y-u-v) (x^2+y^2-u^2-v^2)

lemma edge_value (m : ℕ) (t x y : ℝ) (i k j l : Fin (m+4)) :
    (((m+2:ℕ):ℝ)+1)^2 *
      edgeG (spike m x y) (spike m 1 0) (witness m t) (witness m t) i k j l =
    weightP ((m+2:ℕ):ℝ) t x y (spike m x y i) (spike m x y k) *
      (spike m 1 0 j - spike m 1 0 l)^2 := by
  let a := spike m x y
  let b := spike m 1 0
  rw [edgeG_eq]
  by_cases hi : i = k
  · subst k
    rw [weightP, scaleD]
    ring
  by_cases hj : b j = b l
  · unfold b at hj
    rw [scaleD, hj]
    ring
  have hp := short_ok a hi
  have hq := short_ok b (show j ≠ l from fun h ↦ hj (congrArg b h))
  obtain ⟨hs,hsq⟩ := binary_short hq hj
  unfold a at hp
  unfold b at hs hsq
  rw [witness_norm t _ _ hs hsq, hp.sum, hp.norm, spike_total, spike_sq, weightP,scaleD]
  field_simp

lemma edge_sum (m : ℕ) (t x y : ℝ) :
    (((m+2:ℕ):ℝ)+1)^2 *
      es (edgeG (spike m x y) (spike m 1 0) (witness m t) (witness m t)) =
       (∑ i, ∑ k, weightP ((m+2:ℕ):ℝ) t x y (spike m x y i) (spike m x y k)) *
       (∑ j, ∑ l, (spike m 1 0 j - spike m 1 0 l)^2) := by
  unfold es
  rw [sum_mul]
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [mul_sum]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun l _ ↦ edge_value m t x y i k j l

lemma weight_sum (m : ℕ) (t h : ℝ) :
    let x := -t+h
    let y := -t-h
    let D : ℝ := ((m+2:ℕ):ℝ)
    (∑ i, ∑ k, weightP D t x y (spike m x y i) (spike m x y k)) =
      2 * D * ((x-y)^2*t^2 + (x^2+y^2)*(t^2+(D-1)*h^2)) := by
  intro x y D
  have sym (u v : ℝ) : weightP D t x y u v = weightP D t x y v u := by
    unfold weightP
    rw [show x+y-u-v = x+y-v-u by ring, show x^2+y^2-u^2-v^2 = x^2+y^2-v^2-u^2 by ring]
    ring
  have z (u : ℝ) : weightP D t x y u u = 0 := by unfold weightP; ring
  rw [spike_pair m x y _ sym z]
  unfold weightP polyV x y D
  ring

lemma binary_sum (m : ℕ) :
    (∑ j, ∑ l, (spike m 1 0 j - spike m 1 0 l)^2) = 2 * (((m+2:ℕ):ℝ)+1) := by
  rw [spike_pair m 1 0 (fun u v ↦ (u-v)^2)
    (fun u v ↦ by ring) (fun u ↦ by ring)]
  ring


lemma last_arithmetic {d n Q D E : ℝ} (hd : 0 < d) (hn : n = d+2)
    (h : 2*n^2*D ≤ E) (e : (d+1)^2*E = 2*d*Q*(2*(d+1))) :
    D ≤ 2*d/(n^2*(n-1))*Q := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*n^2*(d+1)^2 by rw [hn]; positivity)
  calc
    _ = (d+1)^2 * (2*n^2*D) := by ring
    _ ≤ (d+1)^2 * E := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by
      rw [e,show n-1=d+1 by linarith]
      have hn' : 0 < n := by linarith
      field_simp


end PeakAux
open PeakAux

theorem peak_cap (m : ℕ) (t h : ℝ) :
    dualLoss (spike m (-t+h) (-t-h)) (spike m 1 0) (witness m t) ≤
      capW ((m+4:ℕ):ℝ) t (-t+h) (-t-h) h := by
  have A := bound_loss (spike m (-t+h) (-t-h)) (spike m 1 0) (witness m t)
  have B := edge_sum m t (-t+h) (-t-h)
  have W := weight_sum m t h
  rw [W, binary_sum] at B
  unfold capW
  have hN : ((m+4:ℕ):ℝ) = ((m+2:ℕ):ℝ) + 2 := by push_cast; ring
  rw [show ((m+4:ℕ):ℝ)-2 = ((m+2:ℕ):ℝ) by linarith only [hN],
    show ((m+4:ℕ):ℝ)-3 = ((m+2:ℕ):ℝ)-1 by linarith only [hN]]
  exact last_arithmetic (by positivity) hN A B
end HHS
end
end

/-! ## PeakContrast -/
section
/-!
Deleting the first two coordinates of a spike leaves a monomial.
Convolution of this monomial applies the
normalized derivative twice, so only two input coefficients enter.
-/

noncomputable section
open Finset Polynomial FiniteFree
namespace HHS
namespace PeakContrastAux

lemma spike_sum (m : ℕ) (x y : ℝ) : ∑ i, spike m x y i = x + y := by
  simp [spike, Fin.sum_univ_succ]

lemma spike_sq (m : ℕ) (x y : ℝ) : ∑ i, spike m x y i ^ 2 = x ^ 2 + y ^ 2 := by
  simp [spike, Fin.sum_univ_succ]

lemma spike_poly (m : ℕ) (x y : ℝ) :
    rootPoly (spike m x y) = (X - C x) * ((X - C y) * X ^ (m+2)) := by
  rw [rootPoly_succ, rootPoly_succ]
  simp [spike, rootPoly_const]

lemma omit_diff (m : ℕ) (x y : ℝ) :
    omitRoot (spike m x y) 0 - omitRoot (spike m x y) 1 = (x - y) • X ^ (m+2) := by
  have h0 : omitRoot (spike m x y) 0 = (X - C y) * X ^ (m+2) := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero (spike m x y 0))
    rw [factor_at, spike_poly]
    rfl
  have h1 : omitRoot (spike m x y) 1 = (X - C x) * X ^ (m+2) := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero (spike m x y 1))
    rw [factor_at, spike_poly, mul_left_comm]
    rfl
  rw [h0, h1, smul_eq_C_mul, map_sub]
  ring

lemma slope_diff (m : ℕ) (x y : ℝ) (b : Vec (m+4)) (φ : Obs) :
    obsSlope (spike m x y) b φ 0 - obsSlope (spike m x y) b φ 1 =
      (x - y) * φ (X ^ (m+2) ⊞[m+4] rootPoly b) := by
  unfold obsSlope slopeP
  rw [← map_sub, ← conv_sub_left, omit_diff, conv_smul_left, map_smul, smul_eq_mul]

lemma twice (m : ℕ) (b : Vec (m+4)) :
    X ^ (m+2) ⊞[m+4] rootPoly b =
      normDeriv (m+3) (normDeriv (m+4) (rootPoly b)) := by
  have hd : (normDeriv (m+4) (rootPoly b)).natDegree ≤ m+3 :=
    (natDegree_normDeriv_le _ _).trans (by rw [natDegree_rootPoly]; omega)
  have hd' : (normDeriv (m+3) (normDeriv (m+4) (rootPoly b))).natDegree ≤ m+2 :=
    (natDegree_normDeriv_le _ _).trans (by omega)
  rw [conv_succ ((natDegree_X_pow_le (m+2)).trans (Nat.le_succ _)),
    conv_succ (natDegree_X_pow_le (m+2)), X_pow_conv hd']

lemma witness_value (m : ℕ) (t x y : ℝ) :
    witness m t (X ^ (m+2) ⊞[m+4] rootPoly (spike m x y)) =
      x * y * (((m : ℝ)+2) * (m+1) / ((m+4) * (m+3))) +
      (x+y) * t * (((m : ℝ)+2) / (m+4)) := by
  have top : (rootPoly (spike m x y)).coeff (m+3) = -(x+y) := by
    rw [coeff_rootPoly_succ, spike_sum]
  have next : (rootPoly (spike m x y)).coeff (m+2) = x*y := by
    have h := two_mul_coeff_rootPoly (spike m x y)
    rw [spike_sum, spike_sq] at h
    linarith only [h]
  rw [twice, witness, twoCoeff_apply]
  simp only [coeff_normDeriv, next, top]
  push_cast
  field_simp
  ring

end PeakContrastAux

open PeakContrastAux in
theorem peak_contrast (m : ℕ) (t x y : ℝ) :
    contrast (spike m x y) (spike m 1 0) (witness m t) 0 1 =
      coefW ((m+4 : ℕ) : ℝ) t x y := by
  rw [contrast, slope_diff, slope_diff, witness_value, witness_value, coefW]
  change (1 - 0) * _ - (x - y) * _ = _
  push_cast
  ring

open PeakContrastAux in
theorem len0_spike (m : ℕ) (x y : ℝ) :
    len0 (spike m x y) = x^2 + y^2 - (x+y)^2 / ((m+4 : ℕ) : ℝ) := by
  rw [len0, sq, sum_sq_balance, variance_eq_sum_sq_div_sub_sq, Fintype.expect_eq_sum_div_card,
    Fintype.card_fin, spike_sum, spike_sq]
  field_simp

end HHS
end
end

/-! ## PeakContinuity -/
section
/-!
# Continuity at collisions for the sparse test

Only the Gram matrix of cofactor coefficients is needed. Its entries
satisfy a recursion in the coefficients of the full polynomial. Thus
the estimates pass through collisions without making a continuous
choice of roots or differentiating any multiple root.
-/

noncomputable section
open Finset Polynomial FiniteFree Filter
open scoped Topology
namespace HHS.PeakRegular

variable {n : ℕ}

def cell (a b : Vec n) (i : Fin n) (k : ℕ) : ℝ :=
  (omitRoot (rootMap a b) i).coeff k

def gram (a b : Vec n) (k l : ℕ) : ℝ := ∑ i, cell a b i k * cell a b i l

lemma cell_sum (a b : Vec n) (k : ℕ) :
    ∑ i, cell a b i k = (full a b).coeff (k+1) * ((k : ℝ) + 1) := by
  unfold cell
  rw [← finsetSum_coeff, sum_omit, full_eq, coeff_derivative]

lemma cell_zero (a b : Vec n) (i : Fin n) :
    rootMap a b i * cell a b i 0 = -(full a b).coeff 0 := by
  rw [← full_eq, ← factor_at (rootMap a b) i, sub_mul, coeff_sub, coeff_X_mul_zero,
    coeff_C_mul, zero_sub, neg_neg]
  rfl

lemma cell_next (a b : Vec n) (i : Fin n) (k : ℕ) :
    cell a b i k = rootMap a b i * cell a b i (k+1) + (full a b).coeff (k+1) := by
  rw [← full_eq, ← factor_at (rootMap a b) i, sub_mul, coeff_sub, coeff_X_mul,
    coeff_C_mul]
  unfold cell
  ring

lemma gram_zero (a b : Vec n) (k : ℕ) :
    gram a b k 0 = (full a b).coeff (k+1) * (∑ i, cell a b i 0) -
      (full a b).coeff 0 * (∑ i, cell a b i (k+1)) := by
  rw [gram, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [cell_next a b i k]
  linear_combination cell a b i (k+1) * cell_zero a b i

lemma gram_next (a b : Vec n) (k l : ℕ) :
    gram a b k (l+1) = gram a b (k+1) l +
      (full a b).coeff (k+1) * (∑ i, cell a b i (l+1)) -
      (full a b).coeff (l+1) * (∑ i, cell a b i (k+1)) := by
  rw [gram, gram, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [cell_next a b i k, cell_next a b i l]
  ring

lemma coeff_cont (k : ℕ) :
    Continuous fun z : Vec n × Vec n ↦ (full z.1 z.2).coeff k :=
  (contDiff_coeff_rootPoly_conv k).continuous

lemma cell_sum_cont (k : ℕ) :
    Continuous fun z : Vec n × Vec n ↦ ∑ i, cell z.1 z.2 i k := by
  simp_rw [cell_sum]
  exact (coeff_cont _).mul continuous_const

lemma gram_cont (k l : ℕ) : Continuous fun z : Vec n × Vec n ↦ gram z.1 z.2 k l := by
  induction l generalizing k with
  | zero =>
    simp_rw [gram_zero]
    exact ((coeff_cont _).mul (cell_sum_cont _)).sub ((coeff_cont _).mul (cell_sum_cont _))
  | succ l ih =>
    simp_rw [gram_next]
    exact ((ih _).add ((coeff_cont _).mul (cell_sum_cont _))).sub
      ((coeff_cont _).mul (cell_sum_cont _))

lemma obs_expand (φ : Obs) (p : ℝ[X]) (h : p.natDegree ≤ n) :
    φ p = ∑ k ∈ range (n+1), p.coeff k * φ (X^k) := by
  have he := congrArg φ (p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le h))
  simpa only [← smul_eq_C_mul, map_sum, map_smul, smul_eq_mul] using he

lemma obs_out_expand (a b : Vec n) (φ : Obs) (i : Fin n) :
    obsOut a b φ i = ∑ k ∈ range (n+1), cell a b i k * φ (X^k) := by
  refine obs_expand φ _ ?_
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => exact (nat_omit _ _).trans (Nat.le_succ _)

lemma obs_sq_expand (a b : Vec n) (φ : Obs) :
    sq (obsOut a b φ) = ∑ k ∈ range (n+1), ∑ l ∈ range (n+1),
      gram a b k l * (φ (X^k) * φ (X^l)) := by
  simp only [sq, obs_out_expand, pow_two, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [gram, sum_mul]
  exact sum_congr rfl fun _ _ ↦ by ring

lemma obs_sq_cont (φ : Obs) : Continuous fun z : Vec n × Vec n ↦ sq (obsOut z.1 z.2 φ) := by
  simp_rw [obs_sq_expand]
  exact continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun _ _ ↦
    (gram_cont _ _).mul continuous_const

lemma full_cont (φ : Obs) : Continuous fun z : Vec n × Vec n ↦ φ (full z.1 z.2) := by
  simp_rw [fun a b : Vec n ↦ obs_expand φ (full a b) (natDegree_conv_le _ _)]
  exact continuous_finsetSum _ fun _ _ ↦ (coeff_cont _).mul continuous_const

lemma obs_slope_eq (a b : Vec n) (φ : Obs) (i : Fin n) :
    obsSlope a b φ i = φ (full a b) - φ (full (a + Pi.single i 1) b) := by
  have he := Bridge.shift_poly a i 1
  rw [one_smul, one_smul] at he
  rw [full, full, he, conv_sub_left, map_sub, sub_sub_cancel]
  rfl

lemma slope_cont (φ : Obs) (i : Fin n) :
    Continuous fun z : Vec n × Vec n ↦ obsSlope z.1 z.2 φ i := by
  simp_rw [obs_slope_eq]
  have h : Continuous fun z : Vec n × Vec n ↦ (z.1 + Pi.single i (1 : ℝ), z.2) :=
    (continuous_fst.add continuous_const).prodMk continuous_snd
  have hh := (full_cont (n := n) φ).comp h
  dsimp only [Function.comp_def] at hh
  exact (full_cont (n := n) φ).sub hh

lemma slope_sq_cont (φ : Obs) :
    Continuous fun z : Vec n × Vec n ↦ sq (obsSlope z.1 z.2 φ) :=
  continuous_finsetSum _ fun i _ ↦ (slope_cont φ i).pow 2

lemma loss_cont (φ : Obs) : Continuous fun z : Vec n × Vec n ↦ dualLoss z.1 z.2 φ := by
  have hs : Continuous fun z : Vec n × Vec n ↦ ∑ i, obsOut z.1 z.2 φ i := by
    simp_rw [sum_obsOut, ← sum_obsSlope]
    exact continuous_finsetSum _ fun i _ ↦ slope_cont φ i
  exact (((obs_sq_cont φ).sub (slope_sq_cont φ)).sub
    ((slope_sq_cont φ).comp continuous_swap)).add ((hs.pow 2).div_const _)

lemma len_cont : Continuous (len0 (n := n)) := by
  unfold len0 sq
  apply continuous_finsetSum
  intro i _
  simp only [Fintype.balance_apply, Fintype.expect_eq_sum_div_card]
  have hs : Continuous fun x : Vec n ↦ ∑ j, x j :=
    continuous_finsetSum _ fun j _ ↦ continuous_apply j
  exact ((continuous_apply i).sub (hs.div_const (Fintype.card (Fin n) : ℝ))).pow 2

lemma contrast_cont (φ : Obs) (i j : Fin n) :
    Continuous fun z : Vec n × Vec n ↦ contrast z.1 z.2 φ i j := by
  have h : Continuous fun x : Vec n ↦ x i - x j :=
    (continuous_apply i).sub (continuous_apply j)
  have hs : Continuous fun z : Vec n × Vec n ↦ obsSlope z.1 z.2 φ i - obsSlope z.1 z.2 φ j :=
    (slope_cont φ i).sub (slope_cont φ j)
  have ha : Continuous fun z : Vec n × Vec n ↦ z.1 i - z.1 j := h.comp continuous_fst
  have hb : Continuous fun z : Vec n × Vec n ↦ z.2 i - z.2 j := h.comp continuous_snd
  have hr := hs.comp continuous_swap
  dsimp only [Function.comp_def, Prod.swap] at hr
  unfold contrast
  exact (hb.mul hs).sub (ha.mul hr)

def tilt (a : Vec n) (r : ℝ) : Vec n := fun i ↦ a i + r * (i.val : ℝ)

lemma tilt_tendsto (a : Vec n) : Tendsto (tilt a) (𝓝[>] (0 : ℝ)) (𝓝 a) := by
  have hc : Continuous (tilt a) :=
    continuous_pi fun _ ↦ continuous_const.add (continuous_id.mul continuous_const)
  have h := hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)
  have hz : tilt a 0 = a := by funext i; simp [tilt]
  rwa [ContinuousWithinAt, hz] at h

lemma tilt_injective (a : Vec n) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Function.Injective (tilt a r) := by
  unfold Function.Injective
  refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
  by_cases he : a i = a j
  · filter_upwards [self_mem_nhdsWithin] with r hr
    intro hij
    have hr' : 0 < r := hr
    simp only [tilt, he, add_right_inj] at hij
    apply Fin.ext
    exact_mod_cast mul_left_cancel₀ hr'.ne' hij
  · have hd := (((continuous_apply i).tendsto a).comp (tilt_tendsto a)).sub
      (((continuous_apply j).tendsto a).comp (tilt_tendsto a))
    filter_upwards [hd.eventually_ne (sub_ne_zero.mpr he)] with r hr
    exact fun hij ↦ (hr (sub_eq_zero.mpr hij)).elim

lemma extend {F G : Vec n × Vec n → ℝ} (hf : Continuous F) (hg : Continuous G)
    (hs : ∀ a b, Function.Injective a → Function.Injective b → F (a,b) ≤ G (a,b))
    (a b : Vec n) : F (a,b) ≤ G (a,b) := by
  have ht := (tilt_tendsto a).prodMk_nhds (tilt_tendsto b)
  apply le_of_tendsto_of_tendsto ((hf.tendsto _).comp ht) ((hg.tendsto _).comp ht)
  filter_upwards [tilt_injective a, tilt_injective b] with r ha hb
  exact hs _ _ ha hb

end HHS.PeakRegular
end
end

/-! ## PeakBridge -/
section
/-!
# Testing a stability constant with polynomial observations

For a simple output, use the two centered lists of observed slopes as
input velocities and the centered observation as a test on the output.
Taking a two-coordinate contrast kills the radial component exactly.
-/

noncomputable section
open Finset Polynomial FiniteFree
open scoped BigOperators
namespace HHS

variable {n : ℕ}

namespace PeakTest

lemma column_poly {a b : Vec n} (hout : SimpleRooted (rootPoly a ⊞[n] rootPoly b))
    (j : Fin n) :
    slopeP a b j = ∑ i, jacobian a b (Pi.single j 1, 0) i • omitRoot (rootMap a b) i := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (strictMono_rootMap hout).injective
  · intro i
    rw [eval_finsetSum, sum_eq_single i]
    · have he : (omitRoot (rootMap a b) i).eval (rootMap a b i) =
          (derivative (rootPoly (rootMap a b))).eval (rootMap a b i) := by
        simp [omitRoot, eval_prod, eval_derivative_rootPoly]
      rw [eval_smul, smul_eq_mul, he, mul_comm, Bridge.column hout]
    · intro k _ hki
      have hz : (omitRoot (rootMap a b) k).eval (rootMap a b i) = 0 := by
        rw [omitRoot, eval_prod]
        exact prod_eq_zero (mem_erase.2 ⟨hki.symm, mem_univ _⟩) (by simp)
      rw [eval_smul, smul_eq_mul, hz, mul_zero]
    · simp
  · cases n with
    | zero => exact Fin.elim0 j
    | succ m =>
      rw [Fintype.card_fin]
      apply Nat.lt_succ_of_le
      apply max_le
      · rw [slopeP, conv_succ (nat_omit _ _)]
        exact natDegree_conv_le _ _
      · apply natDegree_sum_le_of_forall_le
        intro i _
        exact (natDegree_smul_le _ _).trans (nat_omit _ _)

lemma interpolate_slope {a b : Vec n} (hout : SimpleRooted (rootPoly a ⊞[n] rootPoly b))
    (φ : Obs) :
    obsSlope a b (Bridge.interpolate (rootMap a b) (obsOut a b φ)) = obsSlope a b φ := by
  funext j
  unfold obsSlope
  rw [column_poly hout]
  simp only [map_sum, map_smul, Bridge.interpolate_omit (strictMono_rootMap hout).injective]
  rfl

lemma pair {a b : Vec n} (hout : SimpleRooted (rootPoly a ⊞[n] rootPoly b))
    (φ : Obs) (u v : Vec n) :
    dot (obsOut a b φ) (jacobian a b (u, v)) =
      dot u (obsSlope a b φ) + dot v (obsSlope b a φ) := by
  have hφ : obsOut a b φ = obsOut b a φ := by unfold obsOut; rw [rootMap_comm a b]
  rw [Bridge.pair hout, interpolate_slope hout, hφ, rootMap_comm a b,
    interpolate_slope (show SimpleRooted (rootPoly b ⊞[n] rootPoly a) by rwa [conv_comm])]

lemma balance_pair (x y : Vec n) (hy : Centered y) :
    dot (Fintype.balance x) y = dot x y := by
  unfold Centered at hy
  simp only [dot, Fintype.balance_apply, sub_mul, sum_sub_distrib, ← mul_sum, hy,
    mul_zero, sub_zero]

lemma balance_self (x : Vec n) : dot (Fintype.balance x) x = sq (Fintype.balance x) := by
  rw [Bridge.dot_symm, ← balance_pair x _ (Fintype.sum_balance x), Bridge.dot_self]

lemma balance_sq (x : Vec n) :
    sq (Fintype.balance x) = sq x - (∑ i, x i)^2 / n := by
  rw [← balance_self]
  simp only [dot, sq, Fintype.balance_apply, sub_mul, sum_sub_distrib, ← mul_sum,
    Fintype.expect_eq_sum_div_card, Fintype.card_fin, pow_two]
  ring

lemma sub_sq (x y : Vec n) :
    sq (x - y) = sq x + sq y - 2 * dot x y := by
  simpa only [one_smul, one_pow, one_mul, mul_one, add_sub_right_comm, Bridge.dot_symm y x]
    using Bridge.shift_sq y x 1

lemma primal_le_dual {a b : Vec n} (hout : SimpleRooted (rootPoly a ⊞[n] rootPoly b))
    (φ : Obs) :
    defect a b (Fintype.balance (obsSlope a b φ)) (Fintype.balance (obsSlope b a φ))
      ≤ dualLoss a b φ := by
  let u := Fintype.balance (obsSlope a b φ)
  let v := Fintype.balance (obsSlope b a φ)
  let f := Fintype.balance (obsOut a b φ)
  let w := jacobian a b (u, v)
  have hu : ∑ i, u i = 0 := Fintype.sum_balance _
  have hv : ∑ i, v i = 0 := Fintype.sum_balance _
  have hw : Centered w := by
    unfold Centered w
    rw [sum_jacobian hout, hu, hv, add_zero]
  have hp : dot f w = sq u + sq v := by
    rw [balance_pair _ _ hw, pair hout, balance_self, balance_self]
  have hd : dualLoss a b φ = sq f - sq u - sq v := by
    unfold dualLoss f u v
    rw [balance_sq, balance_sq, balance_sq, sum_obsOut, sum_obsSlope, sum_obsSlope,
      full_swap a b]
    ring
  have hz := Bridge.sq_nonneg_vec (f - w)
  rw [sub_sq, hp] at hz
  have hμ : (𝔼 i, u i) = 0 := by rw [Fintype.expect_eq_sum_div_card, hu, zero_div]
  change defect a b u v ≤ _
  rw [defect, hμ, mul_zero, zero_mul, add_zero, hd]
  change sq u + sq v - sq w ≤ _
  linarith only [hz]

lemma diff_sq (x : Vec n) {i j : Fin n} (hij : i ≠ j) :
    (x i - x j)^2 ≤ 2 * sq x := by
  have h : (∑ k ∈ ({i,j} : Finset (Fin n)), x k ^ 2) ≤ sq x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _
  rw [sum_pair hij] at h
  nlinarith only [h, sq_nonneg (x i + x j)]

lemma contrast_sq (x y : Vec n) {i j : Fin n} (hij : i ≠ j) (A B : ℝ) :
    (B * (x i - x j) - A * (y i - y j)) ^ 2 ≤
      2 * (B ^ 2 + A ^ 2) * (sq x + sq y) := by
  have h := mul_le_mul_of_nonneg_left (add_le_add (diff_sq x hij) (diff_sq y hij))
    (by positivity : 0 ≤ B ^ 2 + A ^ 2)
  linear_combination h + sq_nonneg (A * (x i - x j) + B * (y i - y j))

lemma contrast_dist (a b : Vec n) (φ : Obs) {i j : Fin n} (hij : i ≠ j)
    (hs : 0 < len0 a + len0 b) :
    (contrast a b φ i j) ^ 2 ≤
      2 * ((b i - b j)^2 + (a i - a j)^2) * sqDistSplitLocus a b
        (Fintype.balance (obsSlope a b φ), Fintype.balance (obsSlope b a φ)) := by
  let u := Fintype.balance (obsSlope a b φ)
  let v := Fintype.balance (obsSlope b a φ)
  let x := Fintype.balance a
  let y := Fintype.balance b
  let e := (dot x u + dot y v) / (sq x + sq y)
  let p := u - e • x
  let q := v - e • y
  have hmem : (u, v) ∈ separatelyCentered n :=
    mem_separatelyCentered.2 ⟨Fintype.sum_balance _, Fintype.sum_balance _⟩
  have he : sqDistSplitLocus a b (u,v) = sq p + sq q := by
    rw [sqDistSplitLocus_eq hmem]
    change sq u + sq v - (dot x u + dot y v)^2 / (sq x + sq y) = _
    have hp : 0 < sq x + sq y := hs
    rw [Bridge.shift_sq, Bridge.shift_sq]
    dsimp only [e]
    field_simp
    ring
  have hdiff : contrast a b φ i j =
      (b i - b j) * (p i - p j) - (a i - a j) * (q i - q j) := by
    simp only [contrast, p, q, u, v, x, y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Fintype.balance_apply]
    ring
  rw [hdiff, he]
  exact contrast_sq p q hij _ _

lemma simple {K₀ : ℝ} (hn : 3 ≤ n) (hk : 0 ≤ K₀)
    (hc : IsStabilityConstant n (K₀ / n)) (a b : Vec n)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (i j : Fin n) (hij : i ≠ j) (φ : Obs) :
    K₀ * 4 * len0 a * len0 b * (contrast a b φ i j)^2 ≤
      (n : ℝ) * (len0 a + len0 b)^2 * (2*((b i-b j)^2 + (a i-a j)^2)) * dualLoss a b φ := by
  let u := Fintype.balance (obsSlope a b φ)
  let v := Fintype.balance (obsSlope b a φ)
  let E := 2 * ((b i - b j)^2 + (a i - a j)^2)
  have hmem : (u, v) ∈ separatelyCentered n :=
    mem_separatelyCentered.2 ⟨Fintype.sum_balance _, Fintype.sum_balance _⟩
  have h := (hc a b ha hb u v hmem).trans
    (primal_le_dual (simpleRooted_conv_of_injective_left ha b) φ)
  rw [← Bridge.variance_ratio hn] at h
  change K₀ / (n : ℝ) * (4 * len0 a * len0 b / (len0 a + len0 b)^2) *
    sqDistSplitLocus a b (u,v) ≤ _ at h
  have hA : 0 < len0 a := sum_sq_balance_pos ha (by omega)
  have hB : 0 < len0 b := sum_sq_balance_pos hb (by omega)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs : 0 < len0 a + len0 b := add_pos hA hB
  have h' : K₀ * 4 * len0 a * len0 b * sqDistSplitLocus a b (u,v) ≤
      (n : ℝ) * (len0 a + len0 b)^2 * dualLoss a b φ := by
    field_simp at h
    linarith only [h]
  have hE : 0 ≤ E := by unfold E; positivity
  calc
    _ ≤ K₀ * 4 * len0 a * len0 b * (E * sqDistSplitLocus a b (u,v)) :=
      mul_le_mul_of_nonneg_left (contrast_dist a b φ hij hs) (by positivity)
    _ = E * (K₀ * 4 * len0 a * len0 b * sqDistSplitLocus a b (u,v)) := by ring
    _ ≤ E * ((n : ℝ) * (len0 a + len0 b)^2 * dualLoss a b φ) :=
      mul_le_mul_of_nonneg_left h' hE
    _ = _ := by unfold E; ring

end PeakTest

/-- The same estimate holds for every linear functional and for repeated roots. -/
theorem loss_test_obs {n : ℕ} (hn : 3 ≤ n) {K₀ : ℝ} (hk : 0 ≤ K₀)
    (hc : FiniteFree.IsStabilityConstant n (K₀ / n)) (a b : Vec n)
    (i j : Fin n) (hij : i ≠ j) (φ : Obs) :
    K₀ * 4 * len0 a * len0 b * (contrast a b φ i j)^2 ≤
      (n : ℝ) * (len0 a + len0 b)^2 * (2*((b i-b j)^2 + (a i-a j)^2)) * dualLoss a b φ := by
  let F := fun z : Vec n × Vec n ↦
    K₀ * 4 * len0 z.1 * len0 z.2 * (contrast z.1 z.2 φ i j)^2
  let G := fun z : Vec n × Vec n ↦ (n : ℝ) * (len0 z.1 + len0 z.2)^2 *
    (2*((z.2 i - z.2 j)^2 + (z.1 i - z.1 j)^2)) * dualLoss z.1 z.2 φ
  have ha : Continuous fun z : Vec n × Vec n ↦ len0 z.1 :=
    PeakRegular.len_cont.comp continuous_fst
  have hb : Continuous fun z : Vec n × Vec n ↦ len0 z.2 :=
    PeakRegular.len_cont.comp continuous_snd
  have hd : Continuous fun x : Vec n ↦ (x i - x j)^2 :=
    ((continuous_apply i).sub (continuous_apply j)).pow 2
  have hd' : Continuous fun z : Vec n × Vec n ↦ (z.2 i - z.2 j)^2 + (z.1 i - z.1 j)^2 :=
    (hd.comp continuous_snd).add (hd.comp continuous_fst)
  have hf : Continuous F := ((continuous_const.mul ha).mul hb).mul
    ((PeakRegular.contrast_cont φ i j).pow 2)
  have hg : Continuous G := ((continuous_const.mul ((ha.add hb).pow 2)).mul
    (continuous_const.mul hd')).mul (PeakRegular.loss_cont φ)
  exact PeakRegular.extend hf hg (fun x y hx hy ↦ PeakTest.simple hn hk hc x y hx hy i j hij φ) a b

theorem loss_test {n : ℕ} (hn : 3 ≤ n) {K₀ : ℝ} (hk : 0 ≤ K₀)
    (hc : FiniteFree.IsStabilityConstant n (K₀ / n)) (a b : Vec n)
    (i j : Fin n) (hij : i ≠ j) (k l : ℕ) (t : ℝ) :
    K₀ * 4 * len0 a * len0 b * (contrast a b (twoCoeff k l t) i j)^2 ≤
      (n : ℝ) * (len0 a + len0 b)^2 * (2*((b i - b j)^2 + (a i - a j)^2)) *
        dualLoss a b (twoCoeff k l t) :=
  loss_test_obs hn hk hc a b i j hij (twoCoeff k l t)

end HHS
end
end

/-! ## PeakLimit -/
section
/-! The separated roots are kept fixed in the degree limit.
    Only after cancelling a positive factor do we let them coalesce. -/

noncomputable section
open Filter
open scoped Topology
namespace HHS

def Atest (N x y : ℝ) : ℝ := x^2 + y^2 - (x+y)^2 / N

namespace PeakLimitAux

/-- The two coordinates are the reciprocals of N and N-1. -/
def gap (k t x y h : ℝ) (z : ℝ × ℝ) : ℝ :=
  let A := x^2 + y^2 - (x+y)^2 * z.1
  let B := 1 - z.1
  let C := (x-y) * ((1-x-y)*t*(1-2*z.1) - x*y*((1-2*z.1)*(1-2*z.2)))
  let H := 2 * (1-z.2) * ((x-y)^2*t^2*z.1 +
    (x^2+y^2)*(t^2*z.1+(1-3*z.1)*h^2))
  (A+B)^2 * (2*(1+(x-y)^2)) * H - k*4*A*B*C^2

def residual (k t h : ℝ) : ℝ :=
  (2*(t^2+h^2)+1)^2*(1+4*h^2) - 4*k*(t+t^2+h^2)^2

lemma gap_cont (k t x y h : ℝ) : Continuous (gap k t x y h) := by
  unfold gap
  fun_prop

lemma gap_nonneg {k t x y h N : ℝ} (hN : 1 < N)
    (bound : let A := Atest N x y
             let B := Atest N 1 0
             k*4*A*B * (coefW N t x y)^2 ≤
               N*(A+B)^2*(2*(1+(x-y)^2))*capW N t x y h) :
    0 ≤ gap k t x y h (N⁻¹,(N-1)⁻¹) := by
  have hp : 0 < N := by linarith
  have hp' : 0 < N-1 := by linarith
  have ha : Atest N x y = x^2+y^2-(x+y)^2*N⁻¹ := by
    rw [Atest, div_eq_mul_inv]
  have hb : Atest N 1 0 = 1-N⁻¹ := by simp [Atest]
  have hc : coefW N t x y =
      (x-y)*((1-x-y)*t*(1-2*N⁻¹) - x*y*((1-2*N⁻¹)*(1-2*(N-1)⁻¹))) := by
    unfold coefW
    field_simp
    ring
  have hd : N * capW N t x y h =
      2*(1-(N-1)⁻¹)*((x-y)^2*t^2*N⁻¹ +
      (x^2+y^2)*(t^2*N⁻¹+(1-3*N⁻¹)*h^2)) := by
    unfold capW
    field_simp
    ring
  dsimp only [gap]
  rw [← ha, ← hb, ← hc, ← hd, sub_nonneg]
  exact bound.trans_eq (by ring)

lemma reciprocal_limit (j : ℕ) :
    Tendsto (fun m : ℕ ↦ (((m+j:ℕ):ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat j))

lemma gap_zero (k t h : ℝ) :
    gap k t (-t+h) (-t-h) h (0,0) = 8 * (t^2+h^2) * h^2 * residual k t h := by
  dsimp only [gap, residual]
  ring


lemma degree_limit {k t h : ℝ} (hh : 0 < h)
    (bound : ∃ᶠ m : ℕ in atTop,
      let N : ℝ := ((m+4:ℕ):ℝ)
      let x := -t+h
      let y := -t-h
      let A := Atest N x y
      let B := Atest N 1 0
      k*4*A*B * (coefW N t x y)^2 ≤
        N*(A+B)^2*(2*(1+(x-y)^2))*capW N t x y h) :
    0 ≤ residual k t h := by
  have ht := (gap_cont k t (-t+h) (-t-h) h).tendsto (0,0)
  have hseq := (reciprocal_limit 4).prodMk_nhds (reciprocal_limit 3)
  have hp : 0 ≤ gap k t (-t+h) (-t-h) h (0,0) := by
    refine ge_of_tendsto_of_frequently (ht.comp hseq) (bound.mono ?_)
    intro m hm
    have hN : (1:ℝ) < ((m+4:ℕ):ℝ) := by
      push_cast
      linarith [show (0:ℝ) ≤ m by positivity]
    have hs : ((m+4:ℕ):ℝ)-1 = ((m+3:ℕ):ℝ) := by push_cast; ring
    have hw := gap_nonneg (k:=k) (t:=t) (h:=h) (x:=-t+h) (y:=-t-h) hN hm
    rw [hs] at hw
    exact hw
  rw [gap_zero] at hp
  exact nonneg_of_mul_nonneg_right hp (by positivity)

lemma coalesce {k t : ℝ} (hs : ∀ h : ℝ, 0 < h → 0 ≤ residual k t h) :
    0 ≤ residual k t 0 := by
  have hc : Continuous (residual k t) := by unfold residual; fun_prop
  refine ge_of_tendsto' ((hc.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat) ?_
  exact fun m ↦ hs (1/((m:ℝ)+1)) (by positivity)

lemma evaluate {k : ℝ} (h : 0 ≤ residual k ((1+Real.sqrt 3)/2) 0) :
    k ≤ 4-2*Real.sqrt 3 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have ht : ((1+Real.sqrt 3)/2)^2 = (1+Real.sqrt 3)/2 + 1/2 := by
    nlinarith
  have he : residual k ((1+Real.sqrt 3)/2) 0 =
      (4-2*Real.sqrt 3-k)*(2*Real.sqrt 3+3)^2 := by
    unfold residual
    rw [ht]
    linear_combination (8*Real.sqrt 3+9)*hs
  rw [he] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left h (by positivity))

end PeakLimitAux

theorem peak_limit_frequently {k : ℝ}
    (bound : ∃ᶠ m : ℕ in atTop, ∀ t h : ℝ,
      let N : ℝ := ((m+4:ℕ):ℝ)
      let x := -t+h
      let y := -t-h
      let A := Atest N x y
      let B := Atest N 1 0
      k*4*A*B * (coefW N t x y)^2 ≤
        N*(A+B)^2*(2*(1+(x-y)^2))*capW N t x y h) :
    k ≤ 4-2*Real.sqrt 3 := by
  apply PeakLimitAux.evaluate
  apply PeakLimitAux.coalesce
  intro h hh
  exact PeakLimitAux.degree_limit hh (bound.mono fun _ hm ↦ hm _ _)

theorem peak_limit_eventually {k : ℝ}
    (bound : ∀ᶠ m : ℕ in atTop, ∀ t h : ℝ,
      let N : ℝ := ((m+4:ℕ):ℝ)
      let x := -t+h
      let y := -t-h
      let A := Atest N x y
      let B := Atest N 1 0
      k*4*A*B * (coefW N t x y)^2 ≤
        N*(A+B)^2*(2*(1+(x-y)^2))*capW N t x y h) :
    k ≤ 4-2*Real.sqrt 3 :=
  peak_limit_frequently bound.frequently

theorem peak_limit {k : ℝ}
    (bound : ∀ (m : ℕ) (t h : ℝ),
      let N : ℝ := ((m+4:ℕ):ℝ)
      let x := -t+h
      let y := -t-h
      let A := Atest N x y
      let B := Atest N 1 0
      k*4*A*B * (coefW N t x y)^2 ≤
        N*(A+B)^2*(2*(1+(x-y)^2))*capW N t x y h) :
    k ≤ 4-2*Real.sqrt 3 :=
  peak_limit_eventually (Eventually.of_forall bound)

/-- Above the threshold a single choice of separation rules out
    the estimate at every sufficiently large degree. -/
theorem peak_fixed_witness {k : ℝ} (hk : 4-2*Real.sqrt 3 < k) :
    ∃ h : ℝ, 0 < h ∧ ∀ᶠ m : ℕ in atTop,
      let t := (1+Real.sqrt 3)/2
      let N : ℝ := ((m+4:ℕ):ℝ)
      let x := -t+h
      let y := -t-h
      let A := Atest N x y
      let B := Atest N 1 0
      N*(A+B)^2*(2*(1+(x-y)^2))*capW N t x y h <
        k*4*A*B * (coefW N t x y)^2 := by
  by_contra hbad
  apply (not_le.mpr hk)
  apply PeakLimitAux.evaluate
  apply PeakLimitAux.coalesce
  intro h hh
  apply PeakLimitAux.degree_limit hh
  intro he
  exact hbad ⟨h, hh, he.mono fun _ hn ↦ lt_of_not_ge hn⟩

namespace PeakLimitAux

lemma atest_nonneg {N : ℝ} (hN : 2 ≤ N) (x y : ℝ) : 0 ≤ Atest N x y := by
  rw [Atest, sub_nonneg, div_le_iff₀ (by linarith : 0 < N)]
  calc
    (x+y)^2 ≤ (x^2+y^2)*2 := by nlinarith [sq_nonneg (x-y)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hN (by positivity)

end PeakLimitAux

/-- Varying degree-wise coefficients are eventually below each strict
    upper estimate for the limiting threshold. -/
theorem peak_eventual_lt {k : ℕ → ℝ}
    (bound : ∀ᶠ m : ℕ in atTop, ∀ t h : ℝ,
      let N : ℝ := ((m+4:ℕ):ℝ)
      let x := -t+h
      let y := -t-h
      let A := Atest N x y
      let B := Atest N 1 0
      k m*4*A*B * (coefW N t x y)^2 ≤
        N*(A+B)^2*(2*(1+(x-y)^2))*capW N t x y h)
    {z : ℝ} (hz : 4-2*Real.sqrt 3 < z) : ∀ᶠ m : ℕ in atTop, k m < z := by
  by_contra hbad
  have hf : ∃ᶠ m : ℕ in atTop, z ≤ k m := by
    intro hh
    exact hbad (hh.mono fun _ hm ↦ lt_of_not_ge hm)
  apply (not_le.mpr hz)
  apply peak_limit_frequently
  refine (hf.and_eventually bound).mono ?_
  intro m hm t h
  have hN : (2:ℝ) ≤ ((m+4:ℕ):ℝ) := by
    push_cast
    linarith [show (0:ℝ) ≤ m by positivity]
  refine le_trans ?_ (hm.2 t h)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm.1 (by norm_num))
      (PeakLimitAux.atest_nonneg hN _ _))
    (PeakLimitAux.atest_nonneg hN _ _)) (sq_nonneg _)

end HHS
end
end

/-! ## PeakSharp -/
section
/-!
# Optimality of the leading coefficient
We give a sparse test that separates every larger common constant.
-/
open FiniteFree Finset Filter
noncomputable section
namespace HHS

lemma probe_bound {k : ℝ} (hk : 0 ≤ k) (m : ℕ)
    (hc : IsStabilityConstant (m+4) (k/((m+4:ℕ):ℝ))) (t h : ℝ) :
    let N : ℝ := ((m+4:ℕ):ℝ)
    let x := -t+h
    let y := -t-h
    let A := Atest N x y
    let B := Atest N 1 0
    k*4*A*B * (coefW N t x y)^2 ≤
      N*(A+B)^2*(2*(1+(x-y)^2))*capW N t x y h := by
  intro N x y A B
  have h₀ : (0 : Fin (m+4)) ≠ 1 := by simp
  have H := loss_test_obs (by omega) hk hc (spike m x y) (spike m 1 0) 0 1 h₀ (witness m t)
  have D := peak_cap m t h
  rw [peak_contrast, len0_spike, len0_spike] at H
  have s₀ (a b : ℝ) : spike m a b 0 = a := by simp [spike]
  have s₁ (a b : ℝ) : spike m a b 1 = b := by
    change spike m a b (Fin.succ 0) = b
    simp [spike]
  rw [s₀, s₁, s₀, s₁, show ((1:ℝ)-0)^2 = 1 by norm_num] at H
  exact H.trans (mul_le_mul_of_nonneg_left D (by positivity))

theorem uniform_upper {k : ℝ}
    (h : ∃ᶠ n : ℕ in atTop, IsStabilityConstant n (k/n)) :
    k ≤ 4-2*Real.sqrt 3 := by
  by_cases hk : 0 ≤ k
  · apply peak_limit_frequently
    rw [frequently_atTop] at h ⊢
    intro m
    obtain ⟨n,h₁,h₂⟩ := h (m+4)
    obtain ⟨l,rfl⟩ : ∃ l, n=l+4 := ⟨n-4,by omega⟩
    exact ⟨l,by omega,probe_bound hk l h₂⟩
  · have h₃ := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    nlinarith

theorem greatest_uniform : IsGreatest
    {k : ℝ | ∀ n : ℕ, 3 ≤ n → IsStabilityConstant n (k/n)}
    (4-2*Real.sqrt 3) := by
  refine ⟨fun n hn ↦ isStabilityConstant hn, ?_⟩
  intro k h
  exact uniform_upper ((eventually_ge_atTop (3:ℕ)).mono fun n hn ↦ h n hn).frequently
end HHS
end
end

/-! ## PeakBest -/
section
/-! The actual best constants and their limit. -/
noncomputable section
open FiniteFree Finset Filter Topology
open scoped BigOperators
namespace HHS

def best (n : ℕ) : ℝ := sSup {c : ℝ | FiniteFree.IsStabilityConstant n c}

variable {n : ℕ}

lemma admissible_closed (n : ℕ) : IsClosed {c : ℝ | IsStabilityConstant n c} := by
  unfold IsStabilityConstant
  simp only [Set.ofPred_forall]
  repeat' (apply isClosed_iInter; intro)
  apply isClosed_le <;> fun_prop

lemma admissible_bounded (hn : 3 ≤ n) :
    BddAbove {c : ℝ | IsStabilityConstant n c} := by
  refine ⟨1, ?_⟩
  intro c hc
  let a : Vec n := fun i ↦ (i.val:ℝ)
  have ha : Function.Injective a := by
    intro i j e
    apply Fin.ext
    exact_mod_cast (show (i.val:ℝ) = (j.val:ℝ) from e)
  let u := Fintype.balance a
  have hz : ∑ i, u i = 0 := Fintype.sum_balance a
  have hp : 0 < ∑ i, (u i)^2 := sum_sq_balance_pos ha (by omega)
  have hw : (u,-u) ∈ separatelyCentered n := by
    exact mem_separatelyCentered.mpr ⟨hz, by simp [sum_neg_distrib, hz]⟩
  have e := hc a a ha ha u (-u) hw
  have hv := HH.Fisher.variance_pos (by omega) ha
  have hv' : 4 * variance a * variance a / (variance a + variance a)^2 = 1 := by
    field_simp
    ring
  have hμ : (𝔼 i, u i) = 0 := by rw [Fintype.expect_eq_sum_div_card, hz, zero_div]
  rw [hv', mul_one, sqDistSplitLocus_eq hw, defect, hμ] at e
  simp only [Pi.neg_apply, even_two.neg_pow, mul_neg, sum_neg_distrib, add_neg_cancel,
    zero_pow (by decide : (2:ℕ) ≠ 0), zero_div, sub_zero, mul_zero, zero_mul, add_zero] at e
  apply le_of_mul_le_mul_right _ (show 0 < (∑ i, u i^2) + ∑ i, u i^2 from add_pos hp hp)
  rw [one_mul]
  exact e.trans (sub_le_self _ (Bridge.sq_nonneg_vec _))

theorem best_greatest (hn : 3 ≤ n) :
    IsGreatest {c : ℝ | IsStabilityConstant n c} (best n) := by
  have h : Set.Nonempty {c : ℝ | IsStabilityConstant n c} := ⟨_,isStabilityConstant hn⟩
  exact ⟨(admissible_closed n).csSup_mem h (admissible_bounded hn),
    fun _ hc ↦ le_csSup (admissible_bounded hn) hc⟩

theorem best_lower (hn : 3 ≤ n) : 4-2*Real.sqrt 3 ≤ (n:ℝ)*best n := by
  have h : sharp n ≤ best n := (best_greatest hn).2 (isStabilityConstant hn)
  rw [sharp, div_le_iff₀ (by positivity : (0:ℝ) < n), mul_comm (best n)] at h
  exact h

lemma downward (hn : 3 ≤ n) {c b : ℝ} (h : IsStabilityConstant n c) (e : b ≤ c) :
    IsStabilityConstant n b := by
  intro x y hx hy u v hw
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e
    (HH.Fisher.variance_weight_pos (by omega) hx hy).le)
    (HH.Fisher.distance_nonneg _ _ _ _)).trans (h x y hx hy u v hw)

theorem best_limit :
    Tendsto (fun n : ℕ ↦ (n:ℝ)*best n) atTop (𝓝 (4-2*Real.sqrt 3)) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    exact (eventually_ge_atTop (3:ℕ)).mono fun n hn ↦ hb.trans_le (best_lower hn)
  · intro b hb
    by_contra bad
    apply (not_le.mpr hb)
    apply uniform_upper
    have hf : ∃ᶠ n : ℕ in atTop, b ≤ (n:ℝ)*best n := by
      intro h
      exact bad (h.mono fun _ e ↦ lt_of_not_ge e)
    refine (hf.and_eventually (eventually_ge_atTop (3:ℕ))).mono ?_
    rintro n ⟨e,hn⟩
    apply downward hn (best_greatest hn).1
    rw [div_le_iff₀ (by positivity : (0:ℝ) < n), mul_comm]
    exact e


theorem best_infimum :
    IsGLB ((fun n : ℕ ↦ (n:ℝ)*best n) '' Set.Ici (3:ℕ)) (4-2*Real.sqrt 3) := by
  constructor
  · rintro _ ⟨n,hn,rfl⟩
    exact best_lower hn
  · intro b hb
    apply ge_of_tendsto best_limit
    exact (eventually_ge_atTop (3:ℕ)).mono fun n hn ↦ hb ⟨n,hn,rfl⟩

end HHS
end
end

/-! ## PeakAudit -/
section
/-! An independent statement of optimality with the upstream predicate inlined. -/
open Filter Topology FiniteFree

example :
    IsGreatest {k : ℝ | ∀ n : ℕ, 3 ≤ n → FiniteFree.IsStabilityConstant n (k / n)}
      (4 - 2 * Real.sqrt 3) := HHS.greatest_uniform

example (n : ℕ) (hn : 3 ≤ n) :
    IsGreatest {c : ℝ | FiniteFree.IsStabilityConstant n c}
      (sSup {c : ℝ | FiniteFree.IsStabilityConstant n c}) :=
  HHS.best_greatest hn

example :
    Tendsto (fun n : ℕ ↦ (n:ℝ) * sSup {c : ℝ | FiniteFree.IsStabilityConstant n c})
      atTop (𝓝 (4 - 2 * Real.sqrt 3)) := HHS.best_limit

example :
    IsGLB ((fun n : ℕ ↦ (n:ℝ) * sSup {c : ℝ | FiniteFree.IsStabilityConstant n c})
        '' Set.Ici (3:ℕ)) (4 - 2 * Real.sqrt 3) := HHS.best_infimum

#print HHS.best
#check HHS.greatest_uniform
#check HHS.uniform_upper
#check HHS.best_greatest
#check HHS.best_lower
#check HHS.best_limit
#check HHS.best_infimum
#print axioms HHS.best_greatest
#print axioms HHS.greatest_uniform
#print axioms HHS.best_lower
#print axioms HHS.best_limit
#print axioms HHS.best_infimum
end
