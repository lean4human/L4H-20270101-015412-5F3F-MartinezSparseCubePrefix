import Mathlib

def cubeDigits (x : ℕ) : Finset ℕ :=
  (Nat.digits 10 (x ^ 3)).toFinset

def martinezCube (x : ℕ) : Prop :=
  0 < x ∧ (x ^ 3) % 10 ≠ 0 ∧ (cubeDigits x).card ≤ 3

def martinezPrefix (limit : ℕ) : List ℕ :=
  ((List.range limit).map Nat.succ).filterMap
    (fun x => if 0 < x ∧ (x ^ 3) % 10 ≠ 0 ∧ (cubeDigits x).card ≤ 3 then some (x ^ 3) else none)

def martinezPublished : List ℕ :=
  [1, 8, 27, 64, 125, 216, 343, 512, 729, 1331, 2744, 3375, 46656, 238328,
   778688, 1030301, 5177717, 7077888, 9393931, 700227072, 1003003001,
   44474744007, 1000300030001, 1000030000300001, 1331399339931331,
   3163316636166336, 1000003000003000001, 1000000300000030000001,
   1000000030000000300000001]

def wishpool_target_prop : Prop :=
  martinezPrefix 100000001 = martinezPublished ∧
    martinezPrefix 1000000 = martinezPublished.take 26 ∧
    martinezPrefix 1000001 = martinezPublished.take 27
