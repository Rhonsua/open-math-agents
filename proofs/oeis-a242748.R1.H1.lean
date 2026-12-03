import OMAReductions.R_oeis_a242748_R1

/-!
# The finite range of OEIS A242748

For 2 ≤ n ≤ 3000 a single list of 148 indices suffices. Each index is
paired with its prime modulus. Counting primes in successive gaps certifies
the ranks, modular exponentiation certifies the multiplicative orders, and
the union of the shifted membership masks certifies every required sum.

Credit: @Rhonsua
-/

namespace OMA.A242748Finite

namespace PrimeOrderCertificate

/-- Repeated squaring with reduction after every multiplication. -/
def modPow (k q e : ℕ) : ℕ :=
  if h : e = 0 then 1 % q else
    let r := modPow k q (e / 2)
    if e % 2 = 0 then (r * r) % q else (r * r % q * k) % q
termination_by e
decreasing_by omega

theorem modPow_correct (k q e : ℕ) : modPow k q e = k ^ e % q := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [modPow]
    split
    · rename_i he
      simp [he]
    · rename_i he
      rw [ih (e / 2) (by omega)]
      split
      · rename_i hp
        simp only [Nat.mul_mod_mod, Nat.mod_mul_mod, ← pow_add]
        congr 2
        omega
      · rename_i hp
        simp only [Nat.mul_mod_mod, Nat.mod_mul_mod, ← pow_add, ← pow_succ]
        congr 2
        omega

/-- An executable test for order exactly `q - 1` using its prime factors.
The proof works for every `q > 1`; primality of `q` is unnecessary. -/
def orderCheck (k q : ℕ) : Bool :=
  decide (1 < q) && (modPow k q (q - 1) == 1) &&
    (q - 1).primeFactorsList.all (fun p => modPow k q ((q - 1) / p) != 1)

theorem orderCheck_sound (k q : ℕ) (h : orderCheck k q = true) :
    orderOf (k : ZMod q) = q - 1 := by
  simp only [orderCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne] at h
  obtain ⟨⟨hq, hm⟩, hd⟩ := h
  have hpow (e : ℕ) : (k : ZMod q) ^ e = 1 ↔ modPow k q e = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod q), ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt hq, modPow_correct]
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega) ((hpow _).2 hm)
  intro p hp hpd heq
  exact hd p ((Nat.mem_primeFactorsList (by omega)).2 ⟨hp, hpd⟩) ((hpow _).1 heq)

end PrimeOrderCertificate

namespace PrimeRankGaps

/-- On the certificate range every composite has a prime factor at most 117. -/
def primeTest (n : ℕ) : Bool :=
  if 117 < n ∧ n < 13908 then decide (n.Coprime (Nat.factorial 117)) else decide n.Prime

theorem primeTest_eq (n : ℕ) : primeTest n = decide n.Prime := by
  dsimp only [primeTest]
  split
  · rename_i hn
    have h : n.Prime ↔ n.Coprime (Nat.factorial 117) := by
      constructor
      · intro hp
        exact hp.coprime_iff_not_dvd.mpr (fun hd => (Nat.not_le.mpr hn.1) (hp.dvd_factorial.mp hd))
      · intro hc
        by_contra hp
        have hs := Nat.minFac_sq_le_self (n := n) (by omega) hp
        have hm : n.minFac ≤ 117 := by
          by_contra! ha
          nlinarith [hn.2]
        have hf := Nat.minFac_prime (n := n) (by omega)
        exact Nat.not_coprime_of_dvd_of_dvd hf.one_lt (Nat.minFac_dvd n)
          (hf.dvd_factorial.mpr hm) hc
    simpa only [decide_eq_decide] using h.symm
  · rfl

/-- Counts the primes in the interval starting at `start` of length `len`. -/
def countFrom (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => countFrom start len + if primeTest (start + len) then 1 else 0

theorem count_add (start len : ℕ) :
    Nat.count Nat.Prime (start + len) = Nat.count Nat.Prime start + countFrom start len := by
  induction len with
  | zero => simp [countFrom]
  | succ len ih =>
    rw [Nat.add_succ, Nat.count_succ, ih, countFrom, Nat.add_assoc]
    simp only [primeTest_eq, decide_eq_true_eq]

/-- Adjacent rank certificates avoid recounting the primes below each modulus. -/
def ranksOK (start rank : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (k, q) :: rest =>
    decide (start ≤ q ∧ 0 < k ∧ primeTest q = true ∧ rank + countFrom start (q - start) = k - 1) &&
      ranksOK q (k - 1) rest

theorem ranksOK_sound (pairs : List (ℕ × ℕ)) (start rank : ℕ)
    (hr : Nat.count Nat.Prime start = rank) (h : ranksOK start rank pairs = true) :
    ∀ t ∈ pairs, 0 < t.1 ∧ Nat.nth Nat.Prime (t.1 - 1) = t.2 := by
  induction pairs generalizing start rank with
  | nil => simp
  | cons p rest ih =>
    obtain ⟨k, q⟩ := p
    simp only [ranksOK, Bool.and_eq_true, decide_eq_true_eq, primeTest_eq] at h
    obtain ⟨⟨hle, hk, hq, hgap⟩, hrest⟩ := h
    have he : Nat.count Nat.Prime q = k - 1 := by
      have hc := count_add start (q - start)
      rw [Nat.add_sub_of_le hle, hr, hgap] at hc
      exact hc
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact ⟨hk, he ▸ Nat.nth_count hq⟩
    · exact ih q (k - 1) he hrest t ht

end PrimeRankGaps

namespace PrimeSumBits

/-- The bit at position `k` records membership of `k` in the list. -/
def memberBits : List ℕ → ℕ
  | [] => 0
  | k :: ks => 2 ^ k ||| memberBits ks

/-- Union of the shifts of a fixed mask by the elements of a list. -/
def unionShifts (mask : ℕ) : List ℕ → ℕ
  | [] => 0
  | k :: ks => (mask <<< k) ||| unionShifts mask ks

def coverage (xs : List ℕ) : ℕ := unionShifts (memberBits xs) xs

theorem memberBits_spec (xs : List ℕ) (n : ℕ) :
    (memberBits xs).testBit n = true ↔ n ∈ xs := by
  induction xs with
  | nil => simp [memberBits]
  | cons k ks ih =>
    simp only [memberBits, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, List.mem_cons]
    exact or_congr eq_comm Iff.rfl

theorem unionShifts_spec (xs ys : List ℕ) (n : ℕ) :
    (unionShifts (memberBits ys) xs).testBit n = true ↔
      ∃ k ∈ xs, ∃ m ∈ ys, k + m = n := by
  induction xs with
  | nil => simp [unionShifts]
  | cons k ks ih =>
    simp only [unionShifts, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, memberBits_spec, ih]
    constructor
    · rintro (⟨hkn, hm⟩ | ⟨j, hj, m, hm, hsum⟩)
      · exact ⟨k, List.mem_cons_self, n - k, hm, by omega⟩
      · exact ⟨j, List.mem_cons_of_mem _ hj, m, hm, hsum⟩
    · rintro ⟨j, hj, m, hm, hsum⟩
      rcases List.mem_cons.mp hj with rfl | hj
      · left
        exact ⟨by omega, (show n - j = m by omega) ▸ hm⟩
      · exact Or.inr ⟨j, hj, m, hm, hsum⟩

theorem coverage_spec (xs : List ℕ) (n : ℕ) :
    (coverage xs).testBit n = true ↔ ∃ k ∈ xs, ∃ m ∈ xs, k + m = n :=
  unionShifts_spec xs xs n

/-- Blocks of consecutive 1 bits specify intervals of sums covered by a list. -/
theorem sums_of_covering_mask (xs : List ℕ) (lo len : ℕ)
    (hc : coverage xs &&& ((2 ^ len - 1) <<< lo) = ((2 ^ len - 1) <<< lo))
    {n : ℕ} (hl : lo ≤ n) (hu : n < lo + len) :
    ∃ k ∈ xs, ∃ m ∈ xs, k + m = n := by
  have hbit : (((2 ^ len - 1 : ℕ) <<< lo).testBit n) = true := by
    simp [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hl, show n - lo < len by omega]
  have heq := congrArg (fun v : ℕ => v.testBit n) hc
  apply (coverage_spec xs n).1
  simpa only [Nat.testBit_and, hbit, Bool.and_true] using heq

theorem sums_two_through_three_thousand (xs : List ℕ)
    (hc : coverage xs &&& ((2 ^ 2999 - 1) <<< 2) = ((2 ^ 2999 - 1) <<< 2))
    {n : ℕ} (hl : 2 ≤ n) (hu : n ≤ 3000) :
    ∃ k ∈ xs, ∃ m ∈ xs, k + m = n :=
  sums_of_covering_mask xs 2 2999 hc hl (by omega)

end PrimeSumBits

open OMA.S_oeis_a242748

private theorem representationPairs_finite (n : ℕ) :
    {t : ℕ × ℕ | P n t.1 t.2}.Finite := by
  apply ((Set.finite_Iic n).prod (Set.finite_Iic n)).subset
  rintro ⟨k, m⟩ hp
  change P n k m at hp
  obtain ⟨_, _, hsum, _, _⟩ := hp
  exact ⟨Nat.le_add_right k m |>.trans_eq hsum, Nat.le_add_left m k |>.trans_eq hsum⟩

theorem a_pos_of_table_sum (S : Finset ℕ)
    (hS : ∀ j ∈ S, 0 < j ∧ orderOf (j : ZMod (pr j)) = pr j - 1)
    {n k m : ℕ} (hk : k ∈ S) (hm : m ∈ S) (hsum : k + m = n) :
    0 < a n := by
  apply (Set.ncard_pos (representationPairs_finite n)).2
  obtain ⟨hkpos, hko⟩ := hS k hk
  obtain ⟨hmpos, hmo⟩ := hS m hm
  rcases le_total k m with hkm | hmk
  · exact ⟨(k, m), hkpos, hkm, hsum, hko, hmo⟩
  · exact ⟨(m, k), hmpos, hmk, (Nat.add_comm m k).trans hsum, hmo, hko⟩

/-- Positive indices and their prime moduli, in order of increasing rank. -/
private def pairs : List (ℕ × ℕ) :=
  [(1, 2), (2, 3), (3, 5), (6, 13), (7, 17), (10, 29),
   (11, 31), (13, 41), (18, 61), (26, 101), (28, 107), (39, 167),
   (41, 179), (50, 229), (54, 251), (55, 257), (62, 293), (68, 337),
   (71, 353), (79, 401), (85, 439), (95, 499), (107, 587), (109, 599),
   (126, 701), (129, 727), (131, 739), (142, 821), (145, 829), (157, 919),
   (164, 971), (182, 1091), (186, 1109), (198, 1213), (205, 1259), (206, 1277),
   (209, 1289), (219, 1367), (268, 1721), (271, 1741), (286, 1871), (300, 1987),
   (313, 2081), (321, 2131), (343, 2309), (345, 2333), (354, 2383), (358, 2411),
   (367, 2477), (388, 2677), (410, 2819), (416, 2861), (420, 2903), (426, 2957),
   (431, 3001), (449, 3169), (453, 3203), (458, 3251), (477, 3389), (502, 3583),
   (519, 3719), (527, 3793), (549, 3967), (567, 4127), (593, 4339), (595, 4357),
   (600, 4409), (610, 4493), (620, 4583), (645, 4793), (651, 4861), (652, 4871),
   (671, 5009), (715, 5417), (815, 6269), (837, 6449), (872, 6779), (898, 6983),
   (914, 7129), (923, 7219), (950, 7499), (952, 7517), (957, 7547), (1004, 7949),
   (1029, 8209), (1038, 8273), (1046, 8353), (1047, 8363), (1076, 8641), (1079, 8669),
   (1090, 8741), (1112, 8941), (1119, 9007), (1130, 9109), (1162, 9397), (1164, 9413),
   (1166, 9421), (1175, 9479), (1182, 9547), (1187, 9619), (1188, 9623), (1189, 9629),
   (1202, 9743), (1219, 9883), (1223, 9923), (1229, 9973), (1235, 10067), (1246, 10151),
   (1249, 10169), (1258, 10259), (1270, 10343), (1283, 10487), (1287, 10529), (1289, 10559),
   (1291, 10589), (1298, 10639), (1305, 10709), (1308, 10729), (1311, 10753), (1322, 10867),
   (1341, 11069), (1343, 11083), (1345, 11093), (1353, 11171), (1360, 11251), (1372, 11353),
   (1373, 11369), (1376, 11399), (1380, 11443), (1402, 11681), (1467, 12269), (1472, 12323),
   (1482, 12413), (1509, 12637), (1516, 12697), (1527, 12809), (1579, 13297), (1595, 13457),
   (1597, 13469), (1602, 13523), (1610, 13619), (1613, 13649), (1615, 13679), (1620, 13697),
   (1629, 13763), (1636, 13841), (1641, 13883), (1644, 13907)]

private def indices : List ℕ := pairs.map Prod.fst

set_option maxRecDepth 20000 in
private theorem ranks_checked : PrimeRankGaps.ranksOK 0 0 pairs = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem orders_checked :
    pairs.all (fun t => PrimeOrderCertificate.orderCheck t.1 t.2) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem sums_checked :
    PrimeSumBits.coverage indices &&& ((2 ^ 2999 - 1) <<< 2) = ((2 ^ 2999 - 1) <<< 2) := by
  decide +kernel

private theorem good_indices (k : ℕ) (hk : k ∈ indices.toFinset) :
    0 < k ∧ orderOf (k : ZMod (pr k)) = pr k - 1 := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
  obtain ⟨hpos, hprime⟩ := PrimeRankGaps.ranksOK_sound pairs 0 0 rfl ranks_checked t ht
  change 0 < t.1 ∧ orderOf (t.1 : ZMod (Nat.nth Nat.Prime (t.1 - 1))) =
    Nat.nth Nat.Prime (t.1 - 1) - 1
  rw [hprime]
  exact ⟨hpos, PrimeOrderCertificate.orderCheck_sound _ _ (List.all_eq_true.mp orders_checked t ht)⟩

theorem interval_pos {n : ℕ} (hl : 1 < n) (hu : n ≤ 3000) : 0 < a n := by
  obtain ⟨k, hk, m, hm, hsum⟩ :=
    PrimeSumBits.sums_two_through_three_thousand indices sums_checked hl hu
  exact a_pos_of_table_sum indices.toFinset good_indices
    (List.mem_toFinset.mpr hk) (List.mem_toFinset.mpr hm) hsum

end OMA.A242748Finite

theorem OMA.solution : OMA.R_oeis_a242748_R1.H1 := by
  intro n hl hu
  exact OMA.A242748Finite.interval_pos hl hu
