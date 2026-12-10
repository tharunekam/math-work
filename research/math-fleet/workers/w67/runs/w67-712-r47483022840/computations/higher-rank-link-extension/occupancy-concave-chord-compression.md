# All-rank concave-factor chord certificates and opposite-slope compression

Disjoint W67 repeated-fibre lower strand. This is a new integration option for the previously proved exact conditional excess-class formula. It is not a numerical density improvement in this note and is not Lean-formalized.

Fix a proper-class pattern (or a grouped count state) and an interval [l,u]. Write t=(y-l)/(u-l). Split every nonblocking excess-class probability G into its individual competitor factors: these are nonnegative affine functions of y, including constants, as in the selected- and absent-child cases. Every blocking factor 1-G is nonnegative concave: G is a product of nonnegative nonincreasing affine functions, hence G'' >= 0 by the product rule. The summand is a positive constant (e.g. binomial multiplicity) times a product of these nonnegative concave factors f_i. Identically zero factors are permitted.

For lower endpoint values a_i <= f_i(l), b_i <= f_i(u), both nonnegative, concavity gives f_i(y) >= (1-t)a_i+t b_i. Consequently the integral of the summand, excluding its constant multiplicity and interval width, is at least

    Q(a,b) = sum_{j=0}^N C_j j! (N-j)! / (N+1)!,

where C is the ordinary coefficient convolution of the vectors (a_i,b_i), starting with (1). The proof is multiplication of nonnegative chord bounds followed by the beta integral. Repeated identical factors can use a binomial vector directly, and constant factors can be extracted without increasing N. Directed lower endpoint values and directed convolution floors are safe. In contrast to termwise logarithmic means, the certificate can be strictly positive when one or both products of endpoint values vanish; e.g. the two chords t and 1-t have zero endpoint products but integral 1/6.

The uncompressed chord certificate dominates the exact logarithmic mean of the two products A=prod a_i and B=prod b_i, since weighted AM-GM gives (1-t)a_i+t b_i >= a_i^(1-t)b_i^t for positive endpoints, with the zero case by continuity. Thus it also dominates every previously used rational logarithmic-mean lower bound evaluated at A,B.

**Opposite-slope compression.** If (b-a)(d-c) <= 0, then

    ((1-t)a+t b)((1-t)c+t d)
      = (1-t)ac+t bd - t(1-t)(b-a)(d-c)
      >= (1-t)ac+t bd.

So the two chord factors may be replaced by (ac,bd) before convolution, decreasing the degree by one. This is exact if either slope is zero, and otherwise is generally a relaxation. Iteration is valid regardless of which pairs are chosen, because each substitution preserves the two endpoint products and decreases the nonnegative pointwise lower polynomial. The final compressed certificate still dominates the exact logarithmic mean by AM-GM on its remaining chord factors. If a zero-endpoint gain matters, avoid compression that creates a chord with both endpoints zero; alternatively take the maximum with any other independent valid lower certificate. With one factor remaining the integral is exactly (A+B)/2; with none it is the constant 1. These statements apply to every k>r>2 and both selected and absent priority cases, without a gap restriction.

The replay tests all vectors of lengths 1 through 4 with integer endpoints in {0,1,2}; direct subset enumeration checks the beta convolution identity, cross multiplication checks the compressed integral against the original and against the previous rational log-mean bound, and six rational evaluation points check compression direction. These are finite algebra tests, not a proof of the full construction or a native Lean verdict. The proof is the argument above. No large-q execution or new lower-density value is claimed here.

```js
function replay(){
 const fac=[1n];for(let i=1;i<=10;i++)fac.push(fac[i-1]*BigInt(i));
 function integrate(F){let C=[1n];for(const [a,b] of F){const N=Array(C.length+1).fill(0n);for(let j=0;j<C.length;j++){N[j]+=a*C[j];N[j+1]+=b*C[j]}C=N}const n=F.length;return [C.reduce((s,c,j)=>s+c*fac[j]*fac[n-j],0n),fac[n+1]]}
 function brute(F){const n=F.length;let p=0n;for(let m=0;m<2**n;m++){let v=1n,j=0;for(let i=0;i<n;i++){const b=(m>>i)&1;v*=F[i][b];j+=b}p+=v*fac[j]*fac[n-j]}return [p,fac[n+1]]}
 function compress(F){let G=F.map(x=>x.slice()),steps=0;while(true){let pair=null;for(let i=0;i<G.length&&!pair;i++)for(let j=i+1;j<G.length;j++){const [a,b]=G[i],[c,d]=G[j];if((b-a)*(d-c)<=0n){pair=[i,j];break}}if(!pair)break;const [i,j]=pair,[a,b]=G[i],[c,d]=G[j];G[i]=[a*c,b*d];G.splice(j,1);steps++}return [G,steps]}
 let cases=0,merged=0,strictCompressionLoss=0,strictRImprovement=0,zeroEndpointPositive=0,zeroEndpointPositiveAfterCompression=0,pointChecks=0;
 function check(F){let [p,q]=integrate(F),[u,v]=brute(F);if(p*v!==u*q)throw Error("convolution");const [G,steps]=compress(F),[g,h]=integrate(G);if(g*q>p*h)throw Error("compression direction");const a=F.reduce((s,f)=>s*f[0],1n),b=F.reduce((s,f)=>s*f[1],1n),Rnum=6n*a*b*(a+b),Rden=a*a+10n*a*b+b*b;
 if(Rden&&g*Rden<Rnum*h)throw Error("compressed rational mean");if(Rden&&p*Rden>Rnum*q)strictRImprovement++;
 if(steps)merged++;if(g*q<p*h)strictCompressionLoss++;if(a*b===0n&&p>0n)zeroEndpointPositive++;if(a*b===0n&&g>0n)zeroEndpointPositiveAfterCompression++;
 for(let j=0;j<=5;j++){const t=BigInt(j),D=5n;let x=F.reduce((s,[a,b])=>s*((D-t)*a+t*b),1n),y=G.reduce((s,[a,b])=>s*((D-t)*a+t*b),1n);if(y*D**BigInt(F.length-G.length)>x)throw Error("point compression");pointChecks++}cases++}
 function go(F,n){if(!n){check(F);return}for(let a=0n;a<=2n;a++)for(let b=0n;b<=2n;b++)go([...F,[a,b]],n-1)}
 for(let n=1;n<=4;n++)go([],n);
 return {cases,merged,strictCompressionLoss,strictRImprovement,zeroEndpointPositive,zeroEndpointPositiveAfterCompression,pointChecks}
}

console.log(JSON.stringify(replay(),null,2));
```

## Executed receipt

```json
{
  "cases": 7380,
  "merged": 7137,
  "strictCompressionLoss": 3150,
  "strictRImprovement": 2738,
  "zeroEndpointPositive": 4340,
  "zeroEndpointPositiveAfterCompression": 2428,
  "pointChecks": 44280
}
```
