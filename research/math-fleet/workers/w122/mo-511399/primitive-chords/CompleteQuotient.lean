import Init
namespace SixInputs.CompleteQuotient

def norm (D u v : Int) := u^2-D*v^2
def cross (D u v z w : Int) := u*z-D*v*w

theorem step (D M sign P Q P' Q' t u v z w : Int) (Qne : Q≠0)
    (hn : norm D u v=sign*M*Q) (hc : cross D u v z w= -sign*M*P)
    (hp : Q*norm D z w=sign*M*(P^2-D))
    (hP : P'=t*Q-P) (hQ : Q*Q'=D-P'^2) :
    norm D (t*u+z) (t*v+w)=(-sign)*M*Q' ∧
    cross D (t*u+z) (t*v+w) u v= -(-sign)*M*P' ∧
    Q'*norm D u v=(-sign)*M*(P'^2-D) := by
  have en : norm D (t*u+z) (t*v+w)=t^2*norm D u v+2*t*cross D u v z w+norm D z w := by
    unfold norm cross;grind only
  have cr : cross D (t*u+z) (t*v+w) u v=t*norm D u v+cross D u v z w := by
    unfold norm cross;grind only
  refine ⟨?_,?_,?_⟩
  · apply Int.eq_of_mul_eq_mul_left Qne
    rw [en,hn,hc]
    grind only
  · rw [cr,hn,hc,hP]
    grind only
  · rw [hn]
    grind only

theorem seed (D M z : Int) : norm D M 0=M*M ∧ cross D M 0 z 1= -M*(-z) ∧
    M*norm D z 1=M*((-z)^2-D) := by unfold norm cross;grind only

#print axioms step
#print axioms seed
end SixInputs.CompleteQuotient
