import FiniteSearch

namespace A379773.FiniteBox

structure Frame where
  p : ℕ
  cap : ℕ
  highValue : ℕ
  primeProduct : ℕ
  upperA : ℕ
  upperB : ℕ
  upperC : ℕ

def frame (caps : List ℕ) : Frame where
  p := prime (caps.length-1)
  cap := caps.headD 0
  highValue := value caps.reverse
  primeProduct := value (List.replicate caps.length 1)
  upperA := caps.prod
  upperB := shrink caps
  upperC := H caps

def packed : List ℕ → List Frame
  | [] => []
  | c::cs => frame (c::cs) :: packed cs

def fast (oracle : ℕ → ℕ → Bool) (h r : ℕ) (frames : List Frame)
    (least v a b c : ℕ) : Bool :=
  let f := frames.headD (frame [])
  if f.highValue*v ≤ 293388480000 then true
  else if (decide (0<r ∧ h*(f.upperB*b)*4^r + 3^r*(f.upperA*a) ≤ (f.upperA*a)*4^r) : Bool) then true
  else if oracle (f.primeProduct^least*v) ((f.upperA*a)*h-(f.upperC*c)*(h/2+1)) then true
  else
    match frames with
    | [] => false
    | f::fs => (List.range (f.cap+1-least)).all fun k =>
        fast oracle h r fs (least+k) (f.p^(least+k)*v)
          ((least+k)*a) ((least+k-1)*b) (((least+k)/2+1)*c)

theorem valueFrom_replicate (i n k : ℕ) :
    valueFrom i (List.replicate n k) = valueFrom i (List.replicate n 1)^k := by
  induction n generalizing i with
  | zero => simp [valueFrom]
  | succ n ih =>
    simp [List.replicate_succ,valueFrom,ih,Nat.mul_pow]

private theorem hv_append (x y : List ℕ) : value (x++y) = value x * valueFrom x.length y :=
  by simpa only [value,Nat.zero_add] using valueFrom_append 0 x y

private theorem halv_append (x y : List ℕ) : H (x++y) = H x * H y := by simp [H]
private theorem shrink_append (x y : List ℕ) : shrink (x++y) = shrink x * shrink y := by simp [shrink]
private theorem halv_reverse (x : List ℕ) : H x.reverse = H x := by simp [H]
private theorem shrink_reverse (x : List ℕ) : shrink x.reverse = shrink x := by simp [shrink]

theorem fast_eq_search (oracle : ℕ → ℕ → Bool) (h : ℕ)
    (caps suffix : List ℕ) (least : ℕ) :
    fast oracle h (caps.length+suffix.length) (packed caps) least
      (valueFrom caps.length ((suffix++[h])++[1])) suffix.prod (shrink suffix) (H suffix) =
    search oracle h caps suffix least := by
  induction caps generalizing suffix least with
  | nil =>
    simp only [packed, fast, List.headD_nil, frame, List.reverse_nil, List.length_nil,
      List.replicate_zero, List.prod_nil, Nat.zero_add, List.nil_append, search, ratioPass,
      shrink, H, value, valueFrom, List.map_nil, one_mul, one_pow, List.prod_append,
      List.prod_cons, List.map_append, List.map_cons, G, mul_one]
    rfl
  | cons u us ih =>
    have vhi :
        value ((((u::us).reverse++suffix)++[h])++[1]) =
        value (u::us).reverse * valueFrom (u::us).length ((suffix++[h])++[1]) := by
      rw [List.append_assoc, List.append_assoc, hv_append,List.length_reverse]
      simp [List.append_assoc]
    have vlo :
        value (((List.replicate (u::us).length least++suffix)++[h])++[1]) =
        value (List.replicate (u::us).length 1)^least * valueFrom (u::us).length ((suffix++[h])++[1]) := by
      rw [List.append_assoc, List.append_assoc, hv_append, List.length_replicate]
      simp only [value,valueFrom_replicate 0 _ least,List.append_assoc]
    have top :
        G (((u::us).reverse++suffix)++[h]) =
        ((u::us).prod*suffix.prod)*h-(H (u::us)*H suffix)*(h/2+1) := by
      simp only [G,List.prod_append,List.prod_reverse,halv_append,halv_reverse]
      simp [H]
    have guard :
        ratioPass ((u::us).reverse++suffix) h =
        decide (0<(u::us).length+suffix.length ∧
        h*(shrink (u::us)*shrink suffix)*4^((u::us).length+suffix.length) +
        3^((u::us).length+suffix.length)*((u::us).prod*suffix.prod) ≤
        ((u::us).prod*suffix.prod)*4^((u::us).length+suffix.length)) := by
      simp only [ratioPass,shrink_append,shrink_reverse,List.length_append,
        List.length_reverse,List.prod_append,List.prod_reverse]
    rw [search]
    simp only [vhi,vlo,top,guard]
    rw [show packed (u::us) = frame (u::us)::packed us by rfl,fast]
    simp only [List.headD_cons,frame]
    congr 1
    congr 1
    congr 1
    apply List.all_congr rfl
    intro k
    have hh := ih ((least+k)::suffix) (least+k)
    have hind : (u::us).length - 1 = us.length := by simp
    simp only [hind]
    simpa only [List.length_cons,
      List.cons_append,List.prod_cons,shrink,H,List.map_cons,valueFrom,
      Nat.succ_add, Nat.add_succ] using hh

end A379773.FiniteBox
