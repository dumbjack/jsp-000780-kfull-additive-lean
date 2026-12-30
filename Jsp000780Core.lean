import AbcConjecture.NumberFields.Foundations.Statement

namespace Jsp000780Core

open AbcVojtaHyperbolicity Real

/-- A natural number `n` is `k`-full if every prime factor `p` of `n` satisfies `p ^ k ∣ n`. -/
def IsFull (k n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, p ^ k ∣ n

/-- Coprime `k`-full additive triples `(a, b, c)` with `a + b = c`. -/
def KFullAdditiveTriples (k : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {t | 0 < t.1 ∧ 0 < t.2.1 ∧ t.1.Coprime t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧
       IsFull k t.1 ∧ IsFull k t.2.1 ∧ IsFull k t.2.2}

private lemma prod_prime_pow_dvd {s : Finset ℕ} {k m : ℕ}
    (hprime : ∀ p ∈ s, p.Prime) (hdvd : ∀ p ∈ s, p ^ k ∣ m) :
    (∏ p ∈ s, p ^ k) ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_prime : a.Prime := hprime a (Finset.mem_insert_self a s)
    have ha_dvd : a ^ k ∣ m := hdvd a (Finset.mem_insert_self a s)
    have hs_dvd : (∏ p ∈ s, p ^ k) ∣ m :=
      ih (fun p hp => hprime p (Finset.mem_insert_of_mem hp))
        (fun p hp => hdvd p (Finset.mem_insert_of_mem hp))
    have hcop : (a ^ k).Coprime (∏ p ∈ s, p ^ k) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp_prime : p.Prime := hprime p (Finset.mem_insert_of_mem hp)
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact ((Nat.coprime_primes ha_prime hp_prime).2 hne).pow k k
    exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

lemma radical_pow_le_of_isFull {k n : ℕ} (hn : 0 < n) (hfull : IsFull k n) :
    (natRadical n) ^ k ≤ n := by
  unfold natRadical
  rw [← Finset.prod_pow]
  exact Nat.le_of_dvd hn (prod_prime_pow_dvd
    (fun p hp => Nat.prime_of_mem_primeFactors hp)
    (fun p hp => hfull p hp))

lemma natRadical_mul_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    natRadical (m * n) ≤ natRadical m * natRadical n := by
  unfold natRadical
  rw [Nat.primeFactors_mul hm.ne' hn.ne']
  have h_eq := Finset.prod_union_inter (s₁ := m.primeFactors) (s₂ := n.primeFactors) (f := id)
  have h_inter_pos : 1 ≤ ∏ p ∈ m.primeFactors ∩ n.primeFactors, p := by
    refine Finset.one_le_prod fun p hp => ?_
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).one_lt.le
  calc
    ∏ p ∈ m.primeFactors ∪ n.primeFactors, p
        ≤ (∏ p ∈ m.primeFactors ∪ n.primeFactors, p) *
            (∏ p ∈ m.primeFactors ∩ n.primeFactors, p) :=
          Nat.le_mul_of_pos_right _ h_inter_pos
    _ = (∏ p ∈ m.primeFactors, p) * (∏ p ∈ n.primeFactors, p) := by
          simpa using h_eq

/-- For any `k ≥ 4` and coprime `k`-full `a + b = c`, `rad(a*b*c)^4 ≤ c^3`. -/
lemma radical_fourth_pow_le {k a b c : ℕ} (hk : 4 ≤ k)
    (ha : 0 < a) (hb : 0 < b) (hsum : a + b = c)
    (hfa : IsFull k a) (hfb : IsFull k b) (hfc : IsFull k c) :
    (natRadical (a * b * c)) ^ 4 ≤ c ^ 3 := by
  have hc : 0 < c := by omega
  have ha_le : a ≤ c := by omega
  have hb_le : b ≤ c := by omega
  have hrad_pos : 1 ≤ natRadical (a * b * c) := by
    unfold natRadical
    exact Finset.one_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have h4k : (natRadical (a * b * c)) ^ 4 ≤ (natRadical (a * b * c)) ^ k :=
    Nat.pow_le_pow_right hrad_pos hk
  have hmul : natRadical (a * b * c) ≤ natRadical a * natRadical b * natRadical c := by
    calc
      natRadical (a * b * c) ≤ natRadical (a * b) * natRadical c :=
        natRadical_mul_le (Nat.mul_pos ha hb) hc
      _ ≤ (natRadical a * natRadical b) * natRadical c :=
        Nat.mul_le_mul_right _ (natRadical_mul_le ha hb)
  calc
    (natRadical (a * b * c)) ^ 4
        ≤ (natRadical (a * b * c)) ^ k := h4k
    _ ≤ (natRadical a * natRadical b * natRadical c) ^ k := Nat.pow_le_pow_left hmul k
    _ = (natRadical a) ^ k * (natRadical b) ^ k * (natRadical c) ^ k := by ring
    _ ≤ a * b * c := by
        have h1 := radical_pow_le_of_isFull ha hfa
        have h2 := radical_pow_le_of_isFull hb hfb
        have h3 := radical_pow_le_of_isFull hc hfc
        exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
    _ ≤ c * c * c := Nat.mul_le_mul (Nat.mul_le_mul ha_le hb_le) le_rfl
    _ = c ^ 3 := by ring

/-- Explicit computable upper bound: `c ≤ K^16` from `NatAt (1/4) K`. -/
theorem kfull_additive_bound_of_natAt {K k a b c : ℕ} (hk : 4 ≤ k)
    (habc : NatAt ((1 : ℝ) / 4) (K : ℝ))
    (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b) (hsum : a + b = c)
    (hfa : IsFull k a) (hfb : IsFull k b) (hfc : IsFull k c) :
    c ≤ K ^ 16 := by
  have hc : 0 < c := by omega
  have hkey := habc a b c ha hb hcop hsum
  set Kr : ℝ := (K : ℝ)
  set R : ℝ := (natRadical (a * b * c) : ℝ)
  set C : ℝ := (c : ℝ)
  have hC_pos : 0 < C := by positivity
  have hR_nonneg : 0 ≤ R := by positivity
  have hK_nonneg : 0 ≤ Kr := by positivity
  have h54 : C ≤ Kr * R ^ ((5 : ℝ) / 4) := by
    convert hkey using 2
    norm_num
  have hpow16 : C ^ (16 : ℕ) ≤ (Kr * R ^ ((5 : ℝ) / 4)) ^ (16 : ℕ) :=
    pow_le_pow_left₀ hC_pos.le h54 16
  have hR16 : (R ^ ((5 : ℝ) / 4)) ^ (16 : ℕ) = (R ^ (4 : ℕ)) ^ (5 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR_nonneg]
    have h20 : ((5 : ℝ) / 4) * (16 : ℕ) = (20 : ℕ) := by norm_num
    rw [h20, Real.rpow_natCast, ← pow_mul]
  have hradR : R ^ (4 : ℕ) ≤ C ^ (3 : ℕ) := by
    change ((natRadical (a * b * c) : ℕ) : ℝ) ^ (4 : ℕ) ≤ (c : ℝ) ^ (3 : ℕ)
    exact_mod_cast radical_fourth_pow_le hk ha hb hsum hfa hfb hfc
  have hstep : C ^ (16 : ℕ) ≤ Kr ^ (16 : ℕ) * C ^ (15 : ℕ) := by
    calc
      C ^ (16 : ℕ) ≤ Kr ^ (16 : ℕ) * (R ^ ((5 : ℝ) / 4)) ^ (16 : ℕ) := by
        simpa [mul_pow] using hpow16
      _ = Kr ^ (16 : ℕ) * (R ^ (4 : ℕ)) ^ (5 : ℕ) := by rw [hR16]
      _ ≤ Kr ^ (16 : ℕ) * (C ^ (3 : ℕ)) ^ (5 : ℕ) := by gcongr
      _ = Kr ^ (16 : ℕ) * C ^ (15 : ℕ) := by ring
  have hC_le : C ≤ Kr ^ (16 : ℕ) := by
    have hpos15 : 0 < C ^ (15 : ℕ) := pow_pos hC_pos 15
    nlinarith [show C ^ (16 : ℕ) = C * C ^ (15 : ℕ) by ring]
  change (c : ℝ) ≤ (K : ℝ) ^ (16 : ℕ) at hC_le
  exact_mod_cast hC_le

/-- JSP-000780 (finiteness for all `k ≥ 4`):
    For every `k ≥ 4`, there are only finitely many coprime `k`-full triples `(a, b, c)`
    satisfying `a + b = c`. -/
theorem jsp_000780_of_abcQEff (h : AbcQEff) :
    ∀ k ≥ 4, (KFullAdditiveTriples k).Finite := by
  rcases h with ⟨K, _, hK⟩
  have h14 : NatAt ((1 : ℝ) / 4) (K 3 : ℝ) := by
    convert hK 3 using 1
    norm_num
  intro k hk
  set M := (K 3) ^ 16
  have hsub : KFullAdditiveTriples k ⊆
      (Set.Iic M) ×ˢ ((Set.Iic M) ×ˢ (Set.Iic M)) := by
    rintro ⟨a, b, c⟩ ⟨ha, hb, hcop, hsum, hfa, hfb, hfc⟩
    have hcM : c ≤ M := kfull_additive_bound_of_natAt hk h14 ha hb hcop hsum hfa hfb hfc
    dsimp only at hsum
    have ha_le : a ≤ c := by omega
    have hb_le : b ≤ c := by omega
    exact ⟨ha_le.trans hcM, hb_le.trans hcM, hcM⟩
  exact ((Set.finite_Iic M).prod ((Set.finite_Iic M).prod (Set.finite_Iic M))).subset hsub

end Jsp000780Core
