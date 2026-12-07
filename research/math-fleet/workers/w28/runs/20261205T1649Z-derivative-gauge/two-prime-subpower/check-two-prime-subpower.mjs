// Exact finite Euler and dyadic-weight verification; Node >=18.
const gcd=(a,b)=>b?gcd(b,a%b):a;
function frac(a,b){const g=gcd(a,b);return [a/g,b/g];}
function bin(a,b){let k=0;if(a>=b){while(a>=2n*b){b*=2n;k++;}}else{while(a<b){a*=2n;k--;}}return k;}
const N=80000;
const phi=Array.from({length:N+1},(_,i)=>i),pmax=Array(N+1).fill(0),sq=Array(N+1).fill(true);
for(let p=2;p<=N;p++){if(pmax[p])continue;for(let m=p;m<=N;m+=p){pmax[m]=p;phi[m]-=phi[m]/p;}for(let m=p*p;m<=N;m+=p*p)sq[m]=false;}
function check([av,bv]){
 const a=BigInt(av),b=BigInt(bv);let paths=0,subunit=0,compact=0,orderedExclusion=0,largest=0;
 const seen=new Set(), boxes=new Map();
 for(let m=2;m<=N;m++){
  if(!sq[m])continue;
  const p2=pmax[m],A=m/p2,p1=pmax[A];if(!p1)continue;
  const B=A/p1, s=b*BigInt(phi[B]),h=s-a*BigInt(B),hA=b*BigInt(phi[A])-a*BigInt(A),hm=b*BigInt(phi[m])-a*BigInt(m);
  if(h<=0n||hA<=0n||hm<=0n)continue;
  if(hA!==BigInt(p1)*h-s||hm!==BigInt(p2)*hA-b*BigInt(phi[A]))throw Error('defect product');
  // Q_A = q+q(q−1)/(p1−q), q=s/h, p1−q=hA/h.
  if(b*BigInt(phi[A])*h!==s*hA+s*(s-h))throw Error('inverse prime');
  const [nu,du]=frac(hA,h),[nv,dv]=frac(hm,hA);
  if(nu*nv*h!==du*dv*hm)throw Error('two-edge product');
  if(BigInt(p2)*hA<=b*BigInt(A)&&!(hA<b*BigInt(B)))throw Error('automatic upper eligibility');
  const i=bin(nu,du),j=bin(nv,dv);
  const checkBox=(n,d,k)=>k>=0?(d*(2n**BigInt(k))<=n&&n<2n*d*(2n**BigInt(k))):(d<=n*2n**BigInt(-k)&&n*2n**BigInt(-k)<2n*d);
  if(!checkBox(nu,du,i)||!checkBox(nv,dv,j))throw Error('dyadic assignment');
  const key=[B,p1,p2].join('/');if(seen.has(key)||p1>=p2||pmax[B]>=p1)throw Error('ordered multiplicity');seen.add(key);
  const z=[B,i,j].join('/');boxes.set(z,(boxes.get(z)||0)+1);largest=Math.max(largest,boxes.get(z));
  paths++;if(nv<dv)subunit++;if(nv*2n>=dv&&nv<=64n*dv)compact++;
  if(hA<b*BigInt(B))orderedExclusion++;
 }
 return {x:av+'/'+bv,paths,subunit,final_in_half_to_64:compact,earlier_offset_below_start_accuracy:orderedExclusion,joint_boxes:boxes.size,largest_joint_box:largest};
}
const centers=[[3,10],[17,47],[31,58],[71,97]];
console.log(JSON.stringify({squarefree_cap:N,centers:centers.map(check)},null,2));
