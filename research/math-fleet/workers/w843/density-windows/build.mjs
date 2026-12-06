import { createHash } from 'node:crypto';
import { readFileSync, writeFileSync } from 'node:fs';

function buildIngham(source) {
  function replaceOne(value, oldText, newText) {
    const at=value.indexOf(oldText);
    if(at<0 || value.indexOf(oldText,at+1)>=0) throw new Error('ambiguous or missing source anchor: '+oldText.slice(0,110));
    return value.slice(0,at)+newText+value.slice(at+oldText.length);
  }
  const start=source.indexOf('set_option maxHeartbeats 4000000 in\nlemma aen (hZ:Ų)');
  const end=source.indexOf('\nend È\nend\nsection',start);
  if(start<0||end<start) throw new Error('zero-sum derivation missing');
  const original=source.slice(start,end);
  const hypothesis=`/-- Zeta zero density with an explicit coefficient in the height exponent. -/
def W843Density (A : ℝ) : Prop :=
  ∃ B C : ℝ, ∀ σ T : ℝ, 2 ≤ T →
    (∑ᶠ ρ ∈ {ρ : ℂ | Î ρ = 0 ∧ σ ≤ ρ.re ∧ 0 < ρ.re ∧ |ρ.im| ≤ T}, (Ï Î ρ : ℝ))
      ≤ C * T ^ (A * (1 - σ)) * Ñ T ^ B

`;
  let variable=replaceOne(original,`lemma aen (hZ:Ų) (hD:ZD) (hE:EF):
  ∀ᶠ n:ℕ in Ć,∃ p:ℕ,p.Prime∧n<p∧(p-n)^3 ≤ n^2:=by`,`lemma w843_window {θ : ℝ} (half : (1 : ℝ)/2 < θ) (cap : θ ≤ 2/3) (hZ : Ų)
    (hD : ∃ A : ℝ, 0 < 1 - max A 2 * (1-θ) ∧ W843Density A) (hE : EF) :
    ∀ᶠ n : ℕ in Ć,
      (n : ℝ)^θ / 2 ≤ Ö ((n : ℝ) + (n : ℝ)^θ) - Ö n ∧
      ∃ p : ℕ, p.Prime ∧ n < p ∧ ((p-n : ℕ) : ℝ) ≤ (n : ℝ)^θ := by`);
  variable=replaceOne(variable,'set_option maxHeartbeats 4000000 in','set_option warningAsError true in\nset_option maxHeartbeats 4000000 in');
  const b=variable.indexOf(' have hA2:2 ≤ A'),e=variable.indexOf('\n have ya:0 ≤ K',b);
  if(b<0||e<b)throw new Error('density slack input missing');
  variable=variable.slice(0,b)+` have hA2 : 2 ≤ A := le_max_right _ _
 have Apos : 0 < A := by linarith
 have slack : 0 < 1-A*(1-θ) := hA₀
 have reciprocal : A*(1/A)=1 := by field_simp
 set θ₁ := (1-1/A+θ)/2
 set δ := 1-A*(1-θ₁)
 set K := (B+3)/δ
 have hδ : 0 < δ := by
  dsimp only [δ, θ₁]
  nlinarith [reciprocal]
 have hθ₁ : 1/2 ≤ θ₁ ∧ θ₁ < θ := by
  have lower : 1/A ≤ 1/2 := by
   rw [div_le_div_iff₀ Apos (by norm_num : (0:ℝ)<2)]
   linarith
  have upper : 1-θ < 1/A := (lt_div_iff₀ Apos).2 (by nlinarith)
  dsimp only [θ₁]
  constructor <;> linarith`+variable.slice(e);
  variable=replaceOne(variable,'𝔞 (by norm_num:(1:ℝ)/2<2/3) 48','𝔞 half 48');
  variable=replaceOne(variable,'set h:=k^((2:ℝ)/3)','set h:=k^θ');
  variable=replaceOne(variable,'(by norm_num:(2:ℝ)/3 ≤ 1)','(by linarith : θ ≤ 1)');
  const fin=variable.lastIndexOf(' refine ⟨p,Y,hnp,?_⟩');if(fin<0)throw new Error('prime export missing');
  variable=variable.slice(0,fin)+` refine ⟨bdy, p, Y, hnp, ?_⟩
 rw [Nat.cast_sub hnp.le]
 change (p : ℝ) - x ≤ h
 dsimp only [k] at hpy
 linarith`;
  let candidate=source.slice(0,end)+'\n\n'+hypothesis+variable+source.slice(end);
  const q=candidate.indexOf('lemma ar1:∃ A:ℝ,A<3∧∃ B C:ℝ'),body=candidate.indexOf(':=by\n obtain ⟨Q,hC2,Z⟩:=aks',q),next=candidate.indexOf('\nend É\nnamespace É\ndef alu',body);
  if(q<0||body<q||next<body)throw new Error('original density theorem missing');
  const oldHeader=candidate.slice(q,body);
  const fixed=replaceOne(candidate.slice(body,next),'refine ⟨29/10,by norm_num,6,10*G+Ù 6*z+2*Q,λ σ T hT ↦ ?_⟩','refine ⟨6,10*G+Ù 6*z+2*Q,λ σ T hT ↦ ?_⟩');
  candidate=candidate.slice(0,q)+'lemma w843_density_exact : È.W843Density (29/10) '+fixed+'\n'+oldHeader+':=by\n exact ⟨29/10, by norm_num, w843_density_exact⟩'+candidate.slice(next);
  const solution=candidate.indexOf('\ntheorem OMA.solution :');if(solution<0||candidate.indexOf('\ntheorem OMA.solution :',solution+1)>=0)throw new Error('original wrapper absent');
  candidate=candidate.slice(0,solution)+'\n';
  return candidate;
}

const [input, output] = process.argv.slice(2);
if (!input || !output) throw new Error('Usage: node build.mjs canonical-proof.lean InghamInput.lean');
const bytes = readFileSync(input);
const sha256 = data => createHash('sha256').update(data).digest('hex');
const git = createHash('sha1').update('blob ' + bytes.length + '\0').update(bytes).digest('hex');
if (git !== '1ed0f3d4a093f1457941130b286ca4496f2b0c12' || sha256(bytes) !== '283c74dc4b7d769d33062ab34c74619dc41b5b4b85ac6cee1570fd02a7978812')
  throw new Error('The original canonical Ingham source differs from its immutable pin.');
const result = buildIngham(bytes.toString('utf8'));
if (sha256(result) !== 'a5658573f495960addab371d7d2bd8ce3af2830f949f1682066cb23f77661e86') throw new Error('Generated source differs from the independent export.');
writeFileSync(output, result);
console.log(JSON.stringify({ git, original_bytes: bytes.length, original_sha256: sha256(bytes),
  generated_bytes: Buffer.byteLength(result), generated_sha256: sha256(result) }));
