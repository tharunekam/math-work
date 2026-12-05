module
prelude
public import GlobalEarlyRanks
public import GlobalRankEight
public import GlobalNextCoordinate

@[expose] public section
namespace Erdos41.GlobalEarlyContinuation
set_option maxRecDepth 32768
set_option maxHeartbeats 150000000
set_option exponentiation.threshold 16384

/-- A price records the least possible next term after a globally optimal
prefix. Its sharpness includes a verified B₃ row attaining that price. -/
def Price (r : List Nat) (n p q M : Nat) : Prop :=
  (∀f : Fin (n+1) → Nat, (∀i j,i<j → f i<f j) →
    PrefixTransplant.B3 (fun a => ∃i,f i=a) →
    (∀i : Fin n,q*f i.castSucc≤p*(i.val+1)^3) → M≤f (Fin.last n)) ∧
  GlobalCubicCertificate.Attains (r++[M]) (n+1) M ((n+1)^3) n

private theorem price {r : List Nat} {n p q M : Nat}
    (unique : ∀f : Fin n → Nat, (∀i j,i<j → f i<f j) →
      PrefixTransplant.B3 (fun a => ∃i,f i=a) →
      (∀i,q*f i≤p*(i.val+1)^3) → List.ofFn f=r)
    (blocked : FrontierCandidates.empty (fun _ => M-1) 1 r.length r.reverse=true)
    (attain : GlobalCubicCertificate.Attains (r++[M]) (n+1) M ((n+1)^3) n) :
    Price r n p q M :=
  ⟨GlobalNextCoordinate.jump_of_unique n p q M r unique
    (fun {_} hp x supported above present => GlobalNextCoordinate.next_lower hp r M x blocked supported above present),attain⟩

theorem price6 : Price GlobalEarlyRanks.row6 6 33 125 124 :=
  price GlobalEarlyRanks.unique6 (by decide +kernel)
    ⟨by decide,by decide,SortedTripleMask.b3_of_pass _ (by decide +kernel),by decide,by decide,by decide⟩

theorem price7 : Price GlobalEarlyRanks.row7 7 104 343 183 :=
  price GlobalEarlyRanks.unique7 (by decide +kernel)
    ⟨by decide,by decide,SortedTripleMask.b3_of_pass _ (by decide +kernel),by decide,by decide,by decide⟩

theorem price8 : Price GlobalRankEight.row 8 87 256 336 :=
  price GlobalRankEight.unique (by decide +kernel)
    ⟨by decide,by decide,SortedTripleMask.b3_of_pass _ (by decide +kernel),by decide,by decide,by decide⟩

end Erdos41.GlobalEarlyContinuation
#print axioms Erdos41.GlobalEarlyContinuation.price6
#print axioms Erdos41.GlobalEarlyContinuation.price7
#print axioms Erdos41.GlobalEarlyContinuation.price8
