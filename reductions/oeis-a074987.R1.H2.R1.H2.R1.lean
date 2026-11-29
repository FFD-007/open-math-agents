import OMAReductions.R_oeis_a074987_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a074987_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 &lt; n → 1806 ^ 2 ∣ n → ¬ 8 ∣ n →
    (∃ p ∈ ([337, 379, 433, 449, 487, 577, 673, 757, 769, 883] : List ℕ),
      p ∣ n ∧ ¬ p ^ 2 ∣ n) →
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ Nat.totient m = Nat.totient n

def H2 : Prop :=
  ∀ n : ℕ, 0 &lt; n → 1806 ^ 2 ∣ n → ¬ 8 ∣ n →
    (∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ),
      p ∣ n → p ^ 2 ∣ n) →
    (∀ p ∈ ([337, 379, 433, 449, 487, 577, 673, 757, 769, 883] : List ℕ),
      p ∣ n → p ^ 2 ∣ n) →
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ Nat.totient m = Nat.totient n

lemma newPrimeTable :
    ∀ p ∈ ([337, 379, 433, 449, 487, 577, 673, 757, 769, 883] : List ℕ),
      Nat.Prime p ∧ (p - 1) ∣ 1806 ^ 10 ∧ 2 ≤ p := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl &lt;;> norm_num

lemma totient_mul_of_primeFactors_subset (a k : ℕ) (ha : a ≠ 0) (hk : k ≠ 0)
    (h : a.primeFactors ⊆ k.primeFactors) :
    Nat.totient (a * k) = a * Nat.totient k := by
  have e : (a * k).primeFactors = k.primeFactors := by
    rw [Nat.primeFactors_mul ha hk, Finset.union_eq_right.2 h]
  have h1 := Nat.totient_mul_prod_primeFactors (a * k)
  have h2 := Nat.totient_mul_prod_primeFactors k
  rw [e] at h1
  have hP : 0 &lt; ∏ p ∈ k.primeFactors, p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  apply Nat.eq_of_mul_eq_mul_right hP
  rw [h1, mul_assoc a (Nat.totient k), h2]
  ring

lemma switch_of_new_prime {n p : ℕ} (hn : 0 &lt; n) (hd : 1806 ^ 2 ∣ n)
    (hp : p ∈ ([337, 379, 433, 449, 487, 577, 673, 757, 769, 883] : List ℕ))
    (hpn : p ∣ n) (hp2 : ¬ p ^ 2 ∣ n) :
    ∃ m, m ≠ n ∧ m ≤ 2 * n ∧ Nat.totient m = Nat.totient n := by
  have hd' : 1806 ∣ n :=
    (Dvd.intro_left _ (by norm_num : 1806 * 1806 = 1806 ^ 2)).trans hd
  obtain ⟨hpp, hdv, hpLower⟩ := newPrimeTable p hp
  obtain ⟨k, rfl⟩ := hpn
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hn
  have hpk : ¬ p ∣ k := by
    intro h
    apply hp2
    rw [pow_two]
    exact Nat.mul_dvd_mul_left p h
  have ha0 : p - 1 ≠ 0 := by omega
  have hsub : (p - 1).primeFactors ⊆ k.primeFactors := by
    intro q hq
    have hqprime := Nat.prime_of_mem_primeFactors hq
    have hqdiv := Nat.dvd_of_mem_primeFactors hq
    have hq1806 : q ∣ 1806 := hqprime.dvd_of_dvd_pow (hqdiv.trans hdv)
    have hqnk : q ∣ p * k := hq1806.trans hd'
    rcases (Nat.Prime.dvd_mul hqprime).1 hqnk with hqp | hqk
    · have hqdiff : q ∣ p - (p - 1) := Nat.dvd_sub hqp hqdiv
      rw [show p - (p - 1) = 1 by omega] at hqdiff
      exact hqprime.one_lt.ne' (Nat.dvd_one.1 hqdiff)
    · exact Nat.mem_primeFactors.2 ⟨hqprime, hqk, hk0⟩
  have htot : Nat.totient ((p - 1) * k) = Nat.totient (p * k) := by
    rw [totient_mul_of_primeFactors_subset (p - 1) k ha0 hk0 hsub,
      Nat.totient_mul ((Nat.Prime.coprime_iff_not_dvd hpp).2 hpk),
      Nat.totient_prime hpp]
  have hlt : (p - 1) * k &lt; p * k :=
    Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pos_of_ne_zero hk0)
  exact ⟨(p - 1) * k, hlt.ne,
    le_trans hlt.le (Nat.le_mul_of_pos_left _ (by norm_num)), htot⟩

lemma proveH1 : H1 := by
  intro n hn hd h8 ⟨p, hp, hpn, hp2⟩
  exact switch_of_new_prime hn hd hp hpn hp2

theorem main : H1 → H2 → OMA.R_oeis_a074987_R1_H2_R1.H2 := by
  intro h1 h2 n hn hd h8 hold
  by_cases hall :
      ∀ p ∈ ([337, 379, 433, 449, 487, 577, 673, 757, 769, 883] : List ℕ),
        p ∣ n → p ^ 2 ∣ n
  · exact h2 n hn hd h8 hold hall
  · have hbad :
        ∃ p ∈ ([337, 379, 433, 449, 487, 577, 673, 757, 769, 883] : List ℕ),
          p ∣ n ∧ ¬ p ^ 2 ∣ n := by
      push_neg at hall
      exact hall
    obtain ⟨p, hp, hpn, hp2⟩ := hbad
    exact h1 n hn hd h8 ⟨p, hp, hpn, hp2⟩

end OMA.R_oeis_a074987_R1_H2_R1_H2_R1
