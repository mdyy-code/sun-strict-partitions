module


@[expose] public section

/-!
Executable core for the strict partition / totient problem in OEIS A234567,
comment (iii). No external data are read. Construction of the proposed table
is separate from verification of its complete coefficient equations.
-/
namespace StrictCheck

def bound : Nat := 150485

def trial (n : Nat) : Nat → Nat → Nat
  | 0, _ => n
  | fuel+1, d =>
    if n < d*d then n
    else if n % d = 0 then d else trial n fuel (d+1)

def factor (n : Nat) : Nat := trial n n 2

def prime (n : Nat) : Bool := decide (2 ≤ n) && (factor n == n)

def phiAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, n =>
    if n < 2 then n else
      let p := factor n
      let m := n / p
      (if m % p = 0 then p else p-1) * phiAux fuel m

def phi (n : Nat) : Nat := phiAux (n+1) n

def powMod (a m e : Nat) : Nat :=
  if h : e = 0 then 1 % m else
    let b := powMod a m (e / 2)
    if e % 2 = 0 then b * b % m else b * b * a % m
termination_by e
decreasing_by omega

def expo (i : Nat) : Nat :=
  let k : Int := (i : Int) - 320
  (k * (3*k-1) / 2).toNat

def sign (i : Nat) : Int := if i % 2 = 0 then 1 else -1

def terms : List (Nat × Int) :=
  (List.range 641).map fun i => (expo i, sign i)

def atIndex (a : Array Int) (i : Nat) : Int := a[i]?.getD 0

def term (a : Array Int) (n j : Nat) (e : Int) : Int :=
  (if 2*j = n then e else 0) -
  (if j ≤ n then e * atIndex a (n-j) else 0)

def residual (a : Array Int) (n : Nat) : Int :=
  terms.foldl (fun v je => v + term a n je.1 je.2) 0

def build : Nat → Array Int → Array Int
  | 0, a => a
  | k+1, a => build k (a.push (residual a a.size))

def reject (a : Array Int) (k : Nat) : Bool :=
  let y := phi (bound-k)
  let t := phi k + y/2
  if prime (t-1) && prime (t+1) then
    let v := (atIndex a t).toNat+1
    decide (2 < v) && !(powMod 2 v (v-1) == 1)
  else true

def passes (a : Array Int) : Bool :=
  (List.range (bound+1)).all (fun n => residual a n == 0) &&
  (List.range bound).all (fun k => k == 0 || reject a k)

def generated (n : Nat) : Array Int := build (n+1) (Array.emptyWithCapacity (n+1))

end StrictCheck
