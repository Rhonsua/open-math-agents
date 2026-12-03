import OMAReductions.R_oeis_a236552_R1

/-!
# The finite range of OEIS A236552

Two lists certify the entire interval from 4 through 3000. For each entry
of the first list we check the three primes with offsets −1, 1 and 5
from six times that entry. For each entry of the second list we certify
its indexed prime and check that adding six gives a prime.
The bit at position n in the union of shifted membership sets provides
a witness to the required sum.

Credit: @Rhonsua
-/

namespace OMA.A236552Finite

namespace PrimeRankGaps

/-- On the certificate range every composite has a prime factor at most 131. -/
def primeTest (n : ℕ) : Bool :=
  if 131 < n ∧ n < 17424 then decide (n.Coprime (Nat.factorial 131)) else decide n.Prime

theorem primeTest_eq (n : ℕ) : primeTest n = decide n.Prime := by
  dsimp only [primeTest]
  split
  · rename_i hn
    have h : n.Prime ↔ n.Coprime (Nat.factorial 131) := by
      constructor
      · intro hp
        exact hp.coprime_iff_not_dvd.mpr (fun hd => (Nat.not_le.mpr hn.1) (hp.dvd_factorial.mp hd))
      · intro hc
        by_contra hp
        have hs := Nat.minFac_sq_le_self (n := n) (by omega) hp
        have hm : n.minFac ≤ 131 := by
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

end PrimeSumBits

/-- The indices of the certified prime triples. -/
private def triples : List ℕ :=
  [1, 2, 3, 7, 17, 18, 32, 38, 52, 58, 77, 107, 137, 143,
   147, 182, 213, 217, 238, 247, 248, 268, 312, 333, 347, 373, 378, 443,
   448, 542, 577, 588, 612, 653, 667, 688, 753, 773, 798, 822, 828, 872,
   913, 917, 942, 1033, 1138, 1313, 1348, 1372, 1382, 1423, 1477, 1572, 1577, 1722,
   1738, 1743, 1862, 1963, 2018, 2153, 2167, 2282, 2293, 2313, 2317, 2347, 2387, 2438,
   2607, 2622, 2677, 2678, 2698, 2838, 2898]
/-- Right summands and the corresponding indexed primes. -/
private def pairs : List (ℕ × ℕ) :=
  [(3, 5), (4, 7), (5, 11), (6, 13), (7, 17), (9, 23),
   (11, 31), (12, 37), (13, 41), (15, 47), (16, 53), (18, 61),
   (19, 67), (21, 73), (23, 83), (25, 97), (26, 101), (27, 103),
   (28, 107), (32, 131), (36, 151), (37, 157), (39, 167), (40, 173),
   (43, 191), (44, 193), (48, 223), (49, 227), (51, 233), (54, 251),
   (55, 257), (56, 263), (58, 271), (59, 277), (63, 307), (64, 311),
   (67, 331), (69, 347), (71, 353), (73, 367), (74, 373), (76, 383),
   (84, 433), (86, 443), (88, 457), (89, 461), (96, 503), (100, 541),
   (102, 557), (103, 563), (105, 571), (107, 587), (108, 593), (110, 601),
   (111, 607), (112, 613), (116, 641), (118, 647), (119, 653), (123, 677),
   (129, 727), (130, 733), (133, 751), (142, 821), (143, 823), (147, 853),
   (148, 857), (151, 877), (152, 881), (160, 941), (161, 947), (164, 971),
   (165, 977), (167, 991), (170, 1013), (174, 1033), (179, 1063), (181, 1087),
   (182, 1091), (184, 1097), (185, 1103), (187, 1117), (188, 1123), (194, 1181),
   (195, 1187), (199, 1217), (200, 1223), (202, 1231), (206, 1277), (208, 1283),
   (210, 1291), (211, 1297), (212, 1301), (216, 1321), (218, 1361), (219, 1367),
   (224, 1423), (225, 1427), (227, 1433), (229, 1447), (231, 1453), (234, 1481),
   (235, 1483), (236, 1487), (238, 1493), (243, 1543), (245, 1553), (253, 1607),
   (255, 1613), (257, 1621), (260, 1657), (261, 1663), (264, 1693), (271, 1741),
   (272, 1747), (273, 1753), (275, 1777), (276, 1783), (284, 1861), (285, 1867),
   (286, 1871), (287, 1873), (291, 1901), (292, 1907), (298, 1973), (300, 1987),
   (301, 1993), (302, 1997), (305, 2011), (311, 2063), (313, 2081), (314, 2083),
   (321, 2131), (322, 2137), (329, 2207), (332, 2237), (336, 2267), (340, 2287),
   (345, 2333), (347, 2341), (349, 2351), (351, 2371), (352, 2377), (354, 2383),
   (356, 2393), (358, 2411), (359, 2417), (362, 2441), (365, 2467), (372, 2543),
   (374, 2551), (384, 2657), (387, 2671), (388, 2677), (389, 2683), (390, 2687),
   (394, 2707), (396, 2713), (406, 2791), (407, 2797), (412, 2837), (414, 2851),
   (419, 2897), (420, 2903), (426, 2957), (427, 2963), (438, 3061), (441, 3083),
   (453, 3203), (465, 3307), (468, 3323), (479, 3407), (485, 3463), (490, 3511),
   (494, 3533), (506, 3617), (508, 3631), (512, 3671), (515, 3691), (520, 3727),
   (521, 3733), (523, 3761), (528, 3797), (541, 3911), (542, 3917), (554, 4013),
   (556, 4021), (559, 4051), (564, 4093), (571, 4153), (576, 4211), (603, 4441),
   (605, 4451), (606, 4457), (613, 4517), (629, 4651), (642, 4783), (645, 4793),
   (662, 4951), (683, 5107), (717, 5431), (741, 5641), (764, 5821), (814, 6263),
   (1039, 8287), (1119, 9007), (1124, 9043)]

private def rightIndices := pairs.map Prod.fst

set_option maxRecDepth 20000 in
private theorem ranksChecked : PrimeRankGaps.ranksOK 0 0 pairs = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem shiftedChecked : pairs.all (fun t => PrimeRankGaps.primeTest (t.2 + 6)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem triplesChecked :
    triples.all (fun k => decide (0 < k) && PrimeRankGaps.primeTest (6*k-1) &&
      PrimeRankGaps.primeTest (6*k+1) && PrimeRankGaps.primeTest (6*k+5)) = true := by
  decide +kernel

private def coverage := PrimeSumBits.unionShifts (PrimeSumBits.memberBits rightIndices) triples

set_option maxRecDepth 20000 in
private theorem covered : coverage &&& ((2^2997-1) <<< 4) = ((2^2997-1) <<< 4) := by
  decide +kernel

theorem interval (n : ℕ) (hl : 3 < n) (hu : n ≤ 3000) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧
      (6 * k + 5).Prime ∧ (Nat.nth Nat.Prime (n - k - 1) + 6).Prime := by
  have hbit : (((2 ^ 2997 - 1 : ℕ) <<< 4).testBit n) = true := by
    simp only [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega, by omega⟩
  have heq := congrArg (fun v : ℕ => v.testBit n) covered
  have hhit : coverage.testBit n = true := by
    simpa only [Nat.testBit_and, hbit, Bool.and_true] using heq
  obtain ⟨k, hk, m, hm, hsum⟩ := (PrimeSumBits.unionShifts_spec triples rightIndices n).1 hhit
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
  obtain ⟨hmpos, hprime⟩ := PrimeRankGaps.ranksOK_sound pairs 0 0 rfl ranksChecked t ht
  have hthree := List.all_eq_true.mp triplesChecked k hk
  simp only [Bool.and_eq_true, PrimeRankGaps.primeTest_eq, decide_eq_true_eq] at hthree
  obtain ⟨⟨⟨hkpos, h1⟩, h2⟩, h5⟩ := hthree
  have hshift := List.all_eq_true.mp shiftedChecked t ht
  simp only [PrimeRankGaps.primeTest_eq, decide_eq_true_eq] at hshift
  refine ⟨k, hkpos, by omega, h1, h2, h5, ?_⟩
  rwa [show n - k = t.1 by omega, hprime]

end OMA.A236552Finite

theorem OMA.solution : OMA.R_oeis_a236552_R1.H1 :=
  OMA.A236552Finite.interval
