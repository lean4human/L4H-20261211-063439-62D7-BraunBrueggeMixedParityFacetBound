import Target

private def alignedSum62 (a b c : ℕ) : ℕ :=
  let shortest := min a (min b c)
  Finset.sum (Finset.range (shortest + 1)) (fun j =>
    Nat.choose a ((a - shortest) / 2 + j) *
    Nat.choose b ((b - shortest) / 2 + j) *
    Nat.choose c ((c - shortest) / 2 + j))

private def contract62 (parity length : ℕ) : ℕ :=
  if length % 2 = parity then length - 1 else length

private def zeroChoices62 (parity length : ℕ) : ℕ :=
  if length % 2 = parity then length else 1

private def contractedCount62 (parity a b c : ℕ) : ℕ :=
  zeroChoices62 parity a * zeroChoices62 parity b * zeroChoices62 parity c *
    alignedSum62 (contract62 parity a) (contract62 parity b) (contract62 parity c)

private def oddCycleCount62 (length : ℕ) : ℕ :=
  length * Nat.choose (length - 1) ((length - 1) / 2)

private def benchmark62 (n : ℕ) : ℕ :=
  let k := (n + 1) / 2
  let cycleProduct :=
    if k % 2 = 0 then oddCycleCount62 (k + 1) * oddCycleCount62 (k - 1)
    else oddCycleCount62 k * oddCycleCount62 k
  if n % 2 = 0 then 2 * cycleProduct else cycleProduct

private lemma alignedSum62_comm_ab (a b c : ℕ) :
    alignedSum62 a b c = alignedSum62 b a c := by
  unfold alignedSum62
  have hmin : min a (min b c) = min b (min a c) := by omega
  rw [hmin]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma alignedSum62_comm_bc (a b c : ℕ) :
    alignedSum62 a b c = alignedSum62 a c b := by
  unfold alignedSum62
  have hmin : min a (min b c) = min a (min c b) := by omega
  rw [hmin]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma contractedCount62_comm_ab (p a b c : ℕ) :
    contractedCount62 p a b c = contractedCount62 p b a c := by
  unfold contractedCount62
  rw [alignedSum62_comm_ab]
  ring

private lemma contractedCount62_comm_bc (p a b c : ℕ) :
    contractedCount62 p a b c = contractedCount62 p a c b := by
  unfold contractedCount62
  rw [alignedSum62_comm_bc]
  ring

private lemma alignedSum62_le_vand (x y z : ℕ) (hxy : x % 2 = y % 2) (hyz : y % 2 = z % 2) :
    alignedSum62 x y z ≤ Nat.choose x (x / 2) * Nat.choose (y + z) ((y + z) / 2) := by
  unfold alignedSum62
  set s := min x (min y z)
  have hs_le_y : s ≤ y := by omega
  have hs_le_z : s ≤ z := by omega
  have hs_mod : s % 2 = y % 2 := by
    have : s = x ∨ s = y ∨ s = z := by omega
    rcases this with h | h | h <;> omega
  have hstep1 :
      Finset.sum (Finset.range (s + 1)) (fun j =>
        Nat.choose x ((x - s) / 2 + j) *
        Nat.choose y ((y - s) / 2 + j) *
        Nat.choose z ((z - s) / 2 + j)) ≤
      Nat.choose x (x / 2) *
      Finset.sum (Finset.range (s + 1)) (fun j =>
        Nat.choose y ((y - s) / 2 + j) *
        Nat.choose z ((z - s) / 2 + j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.choose_le_middle _ x)
  refine le_trans hstep1 (Nat.mul_le_mul_left _ ?_)
  set m := (y + z) / 2
  have hsum_eq :
      Finset.sum (Finset.range (s + 1)) (fun j =>
        Nat.choose y ((y - s) / 2 + j) * Nat.choose z ((z - s) / 2 + j)) =
      Finset.sum ((Finset.range (s + 1)).image (fun j => (y - s) / 2 + j)) (fun t =>
        Nat.choose y t * Nat.choose z (m - t)) := by
    rw [Finset.sum_image (fun a _ b _ hab => by omega)]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hle_z : (z - s) / 2 + j ≤ z := by omega
    have hsymm : Nat.choose z ((z - s) / 2 + j) = Nat.choose z (z - ((z - s) / 2 + j)) :=
      (Nat.choose_symm hle_z).symm
    have hidx : z - ((z - s) / 2 + j) = m - ((y - s) / 2 + j) := by omega
    rw [hsymm, hidx]
  rw [hsum_eq]
  have hsub : (Finset.range (s + 1)).image (fun j => (y - s) / 2 + j) ⊆ Finset.range (m + 1) := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
    have hjs : j ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Finset.mem_range]
    omega
  have hle_range :
      Finset.sum ((Finset.range (s + 1)).image (fun j => (y - s) / 2 + j)) (fun t =>
        Nat.choose y t * Nat.choose z (m - t)) ≤
      Finset.sum (Finset.range (m + 1)) (fun t =>
        Nat.choose y t * Nat.choose z (m - t)) :=
    Finset.sum_le_sum_of_subset hsub
  have hvand :
      Finset.sum (Finset.range (m + 1)) (fun t =>
        Nat.choose y t * Nat.choose z (m - t)) = Nat.choose (y + z) m := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      Nat.choose y i * Nat.choose z j)]
  rw [hvand] at hle_range
  exact hle_range

private lemma succ_mul_choose_eq62 (n k : ℕ) :
    (n + 1) * Nat.choose n k = Nat.choose (n + 1) (k + 1) * (k + 1) := by
  by_cases hkn : k ≤ n
  · have h1 := Nat.choose_mul_factorial_mul_factorial hkn
    have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ hkn)
    have hsub : n + 1 - (k + 1) = n - k := by omega
    rw [hsub] at h2
    have hfac_n : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
    have hfac_k : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    rw [hfac_n, hfac_k] at h2
    have hmul : (n + 1) * Nat.choose n k * (k.factorial * (n - k).factorial) =
        Nat.choose (n + 1) (k + 1) * (k + 1) * (k.factorial * (n - k).factorial) := by
      calc (n + 1) * Nat.choose n k * (k.factorial * (n - k).factorial)
          = (n + 1) * (Nat.choose n k * k.factorial * (n - k).factorial) := by ring
        _ = (n + 1) * n.factorial := by rw [h1]
        _ = Nat.choose (n + 1) (k + 1) * ((k + 1) * k.factorial) * (n - k).factorial := h2.symm
        _ = Nat.choose (n + 1) (k + 1) * (k + 1) * (k.factorial * (n - k).factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - k))) hmul
  · have h1 : Nat.choose n k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : Nat.choose (n + 1) (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h1, h2]
    ring

private lemma choose_middle_le_mul (a : ℕ) (ha : 1 ≤ a) :
    Nat.choose a (a / 2) ≤ a * Nat.choose (a - 1) ((a - 1) / 2) := by
  rcases Nat.even_or_odd a with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · have hp : 1 ≤ p := by omega
    have h1 : (p + p) / 2 = p := by omega
    have h2 : (p + p - 1) / 2 = p - 1 := by omega
    have h3 : p + p - 1 = (2 * p - 1) := by omega
    rw [h1, h2]
    have hident : p * Nat.choose (p + p) p = (p + p) * Nat.choose (p + p - 1) (p - 1) := by
      have h0 := succ_mul_choose_eq62 (p + p - 1) (p - 1)
      have hsub : (p + p - 1) + 1 = p + p := by omega
      have hsubp : (p - 1) + 1 = p := by omega
      rw [hsub, hsubp] at h0
      linarith
    nlinarith
  · have h1 : (2 * p + 1) / 2 = p := by omega
    have h2 : (2 * p + 1 - 1) / 2 = p := by omega
    have h3 : 2 * p + 1 - 1 = 2 * p := by omega
    rw [h1, h2, h3]
    have hident : (p + 1) * Nat.choose (2 * p + 1) p = (2 * p + 1) * Nat.choose (2 * p) p := by
      have hsym : Nat.choose (2 * p + 1) p = Nat.choose (2 * p + 1) (p + 1) := by
        have := Nat.choose_symm (show p ≤ 2 * p + 1 by omega)
        have heq : 2 * p + 1 - p = p + 1 := by omega
        rw [heq] at this
        exact this.symm
      rw [hsym]
      have := succ_mul_choose_eq62 (2 * p) p
      linarith
    nlinarith

private lemma oddCycleCount62_even (p : ℕ) (hp : 1 ≤ p) :
    oddCycleCount62 (2 * p) = 2 * oddCycleCount62 (2 * p - 1) := by
  unfold oddCycleCount62
  have h1 : (2 * p - 1) / 2 = p - 1 := by omega
  have h2 : (2 * p - 1 - 1) / 2 = p - 1 := by omega
  rw [h1, h2]
  have hident : p * Nat.choose (2 * p - 1) (p - 1) =
      (2 * p - 1) * Nat.choose (2 * p - 2) (p - 1) := by
    have hsym : Nat.choose (2 * p - 1) (p - 1) = Nat.choose (2 * p - 1) p := by
      have := Nat.choose_symm (show p - 1 ≤ 2 * p - 1 by omega)
      have heq : 2 * p - 1 - (p - 1) = p := by omega
      rw [heq] at this
      exact this.symm
    rw [hsym]
    have h0 := succ_mul_choose_eq62 (2 * p - 2) (p - 1)
    have hsub1 : (2 * p - 2) + 1 = 2 * p - 1 := by omega
    have hsub2 : (p - 1) + 1 = p := by omega
    rw [hsub1, hsub2] at h0
    linarith
  have hsub : 2 * p - 1 - 1 = 2 * p - 2 := by omega
  rw [hsub]
  linarith

private lemma g_step (m : ℕ) :
    (m + 1) * oddCycleCount62 (2 * m + 3) = 2 * (2 * m + 3) * oddCycleCount62 (2 * m + 1) := by
  unfold oddCycleCount62
  have h1 : (2 * m + 3 - 1) / 2 = m + 1 := by omega
  have h2 : (2 * m + 1 - 1) / 2 = m := by omega
  have h3 : 2 * m + 3 - 1 = 2 * m + 2 := by omega
  have h4 : 2 * m + 1 - 1 = 2 * m := by omega
  rw [h1, h2, h3, h4]
  have hstep1 : (m + 1) * Nat.choose (2 * m + 2) (m + 1) =
      (2 * m + 2) * Nat.choose (2 * m + 1) m := by
    have := succ_mul_choose_eq62 (2 * m + 1) m
    linarith
  have hstep2 : (m + 1) * Nat.choose (2 * m + 1) m =
      (2 * m + 1) * Nat.choose (2 * m) m := by
    have hsym : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
      have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
      have heq : 2 * m + 1 - m = m + 1 := by omega
      rw [heq] at this
      exact this.symm
    rw [hsym]
    have := succ_mul_choose_eq62 (2 * m) m
    linarith
  have hmul : (m + 1) * ((m + 1) * Nat.choose (2 * m + 2) (m + 1)) =
      (m + 1) * (2 * (2 * m + 1) * Nat.choose (2 * m) m) := by
    have : (2 * m + 2) = 2 * (m + 1) := by omega
    nlinarith
  have hcancel : (m + 1) * Nat.choose (2 * m + 2) (m + 1) =
      2 * (2 * m + 1) * Nat.choose (2 * m) m :=
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < m + 1) hmul
  nlinarith

private lemma g_log_concave (u v : ℕ) (huv : u ≤ v) :
    oddCycleCount62 (2 * u + 1) * oddCycleCount62 (2 * v + 3) ≤
      oddCycleCount62 (2 * u + 3) * oddCycleCount62 (2 * v + 1) := by
  have h1 := g_step u
  have h2 := g_step v
  have hmul :
      (u + 1) * (v + 1) * (oddCycleCount62 (2 * u + 1) * oddCycleCount62 (2 * v + 3)) ≤
      (u + 1) * (v + 1) * (oddCycleCount62 (2 * u + 3) * oddCycleCount62 (2 * v + 1)) := by
    have hlhs :
        (u + 1) * (v + 1) * (oddCycleCount62 (2 * u + 1) * oddCycleCount62 (2 * v + 3)) =
        2 * (u + 1) * (2 * v + 3) *
          (oddCycleCount62 (2 * u + 1) * oddCycleCount62 (2 * v + 1)) := by
      calc (u + 1) * (v + 1) * (oddCycleCount62 (2 * u + 1) * oddCycleCount62 (2 * v + 3))
          = (u + 1) * oddCycleCount62 (2 * u + 1) * ((v + 1) * oddCycleCount62 (2 * v + 3)) := by ring
        _ = (u + 1) * oddCycleCount62 (2 * u + 1) * (2 * (2 * v + 3) * oddCycleCount62 (2 * v + 1)) := by rw [h2]
        _ = 2 * (u + 1) * (2 * v + 3) * (oddCycleCount62 (2 * u + 1) * oddCycleCount62 (2 * v + 1)) := by ring
    have hrhs :
        (u + 1) * (v + 1) * (oddCycleCount62 (2 * u + 3) * oddCycleCount62 (2 * v + 1)) =
        2 * (2 * u + 3) * (v + 1) *
          (oddCycleCount62 (2 * u + 1) * oddCycleCount62 (2 * v + 1)) := by
      calc (u + 1) * (v + 1) * (oddCycleCount62 (2 * u + 3) * oddCycleCount62 (2 * v + 1))
          = ((u + 1) * oddCycleCount62 (2 * u + 3)) * ((v + 1) * oddCycleCount62 (2 * v + 1)) := by ring
        _ = (2 * (2 * u + 3) * oddCycleCount62 (2 * u + 1)) * ((v + 1) * oddCycleCount62 (2 * v + 1)) := by rw [h1]
        _ = 2 * (2 * u + 3) * (v + 1) * (oddCycleCount62 (2 * u + 1) * oddCycleCount62 (2 * v + 1)) := by ring
    rw [hlhs, hrhs]
    have hcoeff : 2 * (u + 1) * (2 * v + 3) ≤ 2 * (2 * u + 3) * (v + 1) := by nlinarith
    exact Nat.mul_le_mul_right _ hcoeff
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private lemma g_prod_le_balanced (u v : ℕ) :
    oddCycleCount62 (2 * u + 1) * oddCycleCount62 (2 * v + 1) ≤
      oddCycleCount62 (2 * ((u + v) / 2) + 1) * oddCycleCount62 (2 * ((u + v + 1) / 2) + 1) := by
  suffices h : ∀ d u v : ℕ, (if u ≤ v then v - u else u - v) = d →
      oddCycleCount62 (2 * u + 1) * oddCycleCount62 (2 * v + 1) ≤
        oddCycleCount62 (2 * ((u + v) / 2) + 1) * oddCycleCount62 (2 * ((u + v + 1) / 2) + 1) by
    exact h _ u v rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro u v hd
    by_cases hle : u ≤ v
    · simp only [hle, ↓reduceIte] at hd
      by_cases h1 : v - u ≤ 1
      · have hu : u = (u + v) / 2 := by omega
        have hv : v = (u + v + 1) / 2 := by omega
        rw [← hu, ← hv]
      · have huv2 : u + 2 ≤ v := by omega
        have hstep := g_log_concave u (v - 1) (by omega)
        have hv1 : 2 * (v - 1) + 3 = 2 * v + 1 := by omega
        have hv2 : 2 * (v - 1) + 1 = 2 * (v - 1) + 1 := rfl
        have hu1 : 2 * u + 3 = 2 * (u + 1) + 1 := by omega
        rw [hv1, hu1] at hstep
        have hd' : (if u + 1 ≤ v - 1 then (v - 1) - (u + 1) else (u + 1) - (v - 1)) < d := by
          split_ifs <;> omega
        have hrec := ih _ hd' (u + 1) (v - 1) rfl
        have hsum : (u + 1) + (v - 1) = u + v := by omega
        rw [hsum] at hrec
        exact le_trans hstep hrec
    · simp only [hle, ↓reduceIte] at hd
      have hcomm : oddCycleCount62 (2 * u + 1) * oddCycleCount62 (2 * v + 1) =
          oddCycleCount62 (2 * v + 1) * oddCycleCount62 (2 * u + 1) := mul_comm _ _
      rw [hcomm]
      have hsum : u + v = v + u := add_comm u v
      rw [hsum]
      by_cases h1 : u - v ≤ 1
      · have hv : v = (v + u) / 2 := by omega
        have hu : u = (v + u + 1) / 2 := by omega
        rw [← hv, ← hu]
      · have hstep := g_log_concave v (u - 1) (by omega)
        have hu1 : 2 * (u - 1) + 3 = 2 * u + 1 := by omega
        have hv1 : 2 * v + 3 = 2 * (v + 1) + 1 := by omega
        rw [hu1, hv1] at hstep
        have hd' : (if v + 1 ≤ u - 1 then (u - 1) - (v + 1) else (v + 1) - (u - 1)) < d := by
          split_ifs <;> omega
        have hrec := ih _ hd' (v + 1) (u - 1) rfl
        have hsum2 : (v + 1) + (u - 1) = v + u := by omega
        rw [hsum2] at hrec
        exact le_trans hstep hrec

private lemma main_wlog (n a b c : ℕ) (hn : 3 ≤ n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsum : a + b + c = n + 1) (hab : a % 2 = b % 2) (hbc : b % 2 ≠ c % 2) :
    contractedCount62 0 a b c + contractedCount62 1 a b c ≤ benchmark62 n := by
  have h1 :
      contractedCount62 0 a b c + contractedCount62 1 a b c =
      a * b * alignedSum62 (a - 1) (b - 1) c + c * alignedSum62 a b (c - 1) := by
    unfold contractedCount62 zeroChoices62 contract62
    by_cases ha0 : a % 2 = 0
    · have hb0 : b % 2 = 0 := by omega
      have hc0 : c % 2 ≠ 0 := by omega
      have hc1 : c % 2 = 1 := by omega
      have ha1 : a % 2 ≠ 1 := by omega
      have hb1 : b % 2 ≠ 1 := by omega
      simp [ha0, hb0, hc1]
    · have ha1 : a % 2 = 1 := by omega
      have hb1 : b % 2 = 1 := by omega
      have hc0 : c % 2 = 0 := by omega
      have hb0 : b % 2 ≠ 0 := by omega
      have hc1 : c % 2 ≠ 1 := by omega
      simp [ha1, hb1, hc0]
      ring
  rw [h1]
  have hv1 : alignedSum62 (a - 1) (b - 1) c ≤
      Nat.choose (a - 1) ((a - 1) / 2) * Nat.choose (b - 1 + c) ((b - 1 + c) / 2) :=
    alignedSum62_le_vand (a - 1) (b - 1) c (by omega) (by omega)
  have hv2 : alignedSum62 a b (c - 1) ≤
      Nat.choose a (a / 2) * Nat.choose (b + (c - 1)) ((b + (c - 1)) / 2) :=
    alignedSum62_le_vand a b (c - 1) hab (by omega)
  have hbc_eq : b - 1 + c = b + c - 1 := by omega
  have hbc_eq2 : b + (c - 1) = b + c - 1 := by omega
  rw [hbc_eq] at hv1
  rw [hbc_eq2] at hv2
  have hmid : Nat.choose a (a / 2) ≤ a * Nat.choose (a - 1) ((a - 1) / 2) :=
    choose_middle_le_mul a ha
  have hcomb :
      a * b * alignedSum62 (a - 1) (b - 1) c + c * alignedSum62 a b (c - 1) ≤
      oddCycleCount62 a * oddCycleCount62 (b + c) := by
    unfold oddCycleCount62
    have t1 : a * b * alignedSum62 (a - 1) (b - 1) c ≤
        a * b * (Nat.choose (a - 1) ((a - 1) / 2) * Nat.choose (b + c - 1) ((b + c - 1) / 2)) :=
      Nat.mul_le_mul_left _ hv1
    have t2 : c * alignedSum62 a b (c - 1) ≤
        c * (a * Nat.choose (a - 1) ((a - 1) / 2) * Nat.choose (b + c - 1) ((b + c - 1) / 2)) := by
      refine Nat.mul_le_mul_left _ (le_trans hv2 ?_)
      exact Nat.mul_le_mul_right _ hmid
    calc a * b * alignedSum62 (a - 1) (b - 1) c + c * alignedSum62 a b (c - 1)
        ≤ a * b * (Nat.choose (a - 1) ((a - 1) / 2) * Nat.choose (b + c - 1) ((b + c - 1) / 2)) +
          c * (a * Nat.choose (a - 1) ((a - 1) / 2) * Nat.choose (b + c - 1) ((b + c - 1) / 2)) :=
            Nat.add_le_add t1 t2
      _ = a * Nat.choose (a - 1) ((a - 1) / 2) *
          ((b + c) * Nat.choose (b + c - 1) ((b + c - 1) / 2)) := by ring
  refine le_trans hcomb ?_
  have hbc_sum : b + c = n + 1 - a := by omega
  rw [hbc_sum]
  unfold benchmark62
  set k := (n + 1) / 2
  by_cases hn_even : n % 2 = 0
  · -- n = 2k is even, so a, b are even, c is odd, a = 2p (p >= 1), n + 1 - a = 2v + 1
    have ha_even : a % 2 = 0 := by omega
    set p := a / 2
    have hp : 1 ≤ p := by omega
    have ha_eq : a = 2 * p := by omega
    set v := (n + 1 - a) / 2
    have hd_eq : n + 1 - a = 2 * v + 1 := by omega
    rw [hd_eq, ha_eq, oddCycleCount62_even p hp]
    simp only [hn_even, ↓reduceIte]
    have h2p1 : 2 * p - 1 = 2 * (p - 1) + 1 := by omega
    rw [h2p1, mul_assoc]
    refine Nat.mul_le_mul_left 2 ?_
    have hbal := g_prod_le_balanced (p - 1) v
    have hsum_pv : (p - 1) + v = k - 1 := by omega
    rw [hsum_pv] at hbal
    by_cases hk : k % 2 = 0
    · simp only [hk, ↓reduceIte]
      have hL : 2 * ((k - 1) / 2) + 1 = k - 1 := by omega
      have hR : 2 * ((k - 1 + 1) / 2) + 1 = k + 1 := by omega
      rw [hL, hR] at hbal
      rw [mul_comm (oddCycleCount62 (k + 1))]
      exact hbal
    · simp only [hk, ↓reduceIte]
      have hL : 2 * ((k - 1) / 2) + 1 = k := by omega
      have hR : 2 * ((k - 1 + 1) / 2) + 1 = k := by omega
      rw [hL, hR] at hbal
      exact hbal
  · -- n = 2k - 1 is odd, so a, b are odd, c is even, a = 2u + 1, n + 1 - a = 2v + 1
    have ha_odd : a % 2 = 1 := by omega
    set u := a / 2
    have ha_eq : a = 2 * u + 1 := by omega
    set v := (n + 1 - a) / 2
    have hd_eq : n + 1 - a = 2 * v + 1 := by omega
    rw [hd_eq, ha_eq]
    simp only [hn_even, ↓reduceIte]
    have hbal := g_prod_le_balanced u v
    have hsum_uv : u + v = k - 1 := by omega
    rw [hsum_uv] at hbal
    by_cases hk : k % 2 = 0
    · simp only [hk, ↓reduceIte]
      have hL : 2 * ((k - 1) / 2) + 1 = k - 1 := by omega
      have hR : 2 * ((k - 1 + 1) / 2) + 1 = k + 1 := by omega
      rw [hL, hR] at hbal
      rw [mul_comm (oddCycleCount62 (k + 1))]
      exact hbal
    · simp only [hk, ↓reduceIte]
      have hL : 2 * ((k - 1) / 2) + 1 = k := by omega
      have hR : 2 * ((k - 1 + 1) / 2) + 1 = k := by omega
      rw [hL, hR] at hbal
      exact hbal

theorem wishpool_solution : wishpool_target_prop := by
  intro n a b c hn ha hb hc hsum hmix
  change contractedCount62 0 a b c + contractedCount62 1 a b c ≤ benchmark62 n
  by_cases hab : a % 2 = b % 2
  · have hbc : b % 2 ≠ c % 2 := by omega
    exact main_wlog n a b c hn ha hb hc hsum hab hbc
  · by_cases hbc : b % 2 = c % 2
    · rw [contractedCount62_comm_ab 0 a b c, contractedCount62_comm_ab 1 a b c,
          contractedCount62_comm_bc 0 b a c, contractedCount62_comm_bc 1 b a c]
      exact main_wlog n b c a hn hb hc ha (by omega) hbc (by omega)
    · have hac : a % 2 = c % 2 := by omega
      rw [contractedCount62_comm_bc 0 a b c, contractedCount62_comm_bc 1 a b c]
      exact main_wlog n a c b hn ha hc hb (by omega) hac (by omega)
