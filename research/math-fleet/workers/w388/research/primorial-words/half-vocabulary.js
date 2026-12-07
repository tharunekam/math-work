// Enumerate physically observed offset words at a fixed prefix phase.
// Cross-check short catalogs by explicit enumeration of every eligible k-subset.
const allPrimes=[2,3,5,7,11,13,17];
const product=ps=>ps.reduce((v,p)=>v*p,1);
const wheel=x=>product(allPrimes.filter(p=>p<=x));
function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
function choose(n,k){if(k>n)return 0;let b=1;for(let i=1;i<=k;i++)b=b*(n+1-i)/i;return b;}
function* pick(xs,k,start=0,now=[]){if(now.length===k){yield String(now);return;}for(let i=start;i<=xs.length-k+now.length;i++){now.push(xs[i]);yield*pick(xs,k,i+1,now);now.pop();}}
const tables=[];
for (const x of [5,7,11,13,17]){
  const P=wheel(x),units=[];
  for(let i=1;i<P;i++){if(gcd(i,P)===1)units.push(i);}
  for(const w of [2,3,5].filter(w=>w<=x)){
    const Q=wheel(w);
    for(const k of [2,3,4,6]){
      const cap=70, phase=new Map();
      for(let r=0;r<Q;r++)if(gcd(r,Q)===1)phase.set(r,new Map());
      for(let i=0;i+k<units.length;i++){
        const a=units[i],span=units[i+k]-a;if(span>cap)continue;
        const S=units.slice(i+1,i+k+1).map(t=>t-a);
        phase.get(a%Q).set(String(S),span);
      }
      let maximum=0,best=null,windowsChecked=0,reverseTests=0;
      for(let D=1;D<=cap;D++)for(const [r,language] of phase){
        const E=Array.from({length:D},(_,j)=>j+1).filter(d=>gcd(r+d,Q)===1);
        if(E.length<k)continue;
        windowsChecked++;
        const count=[...language.values()].filter(v=>v<=D).length;
        const total=choose(E.length,k);
        if(x<=7&&D<=24){
          let brute=0;for(const S of pick(E,k))if(language.has(S))brute++;
          if(brute!==count)throw Error('literal subset census mismatch');
        }
        if(count>total)throw Error('phase upper bound');
        const t=Math.floor(3*D/4),left=choose(E.filter(d=>d<=t).length,k);
        if(count>left){
          reverseTests++;
          if(![...language.values()].some(v=>t<v&&v<=D))throw Error('terminal offset inequality');
        }
        if(2*count>=total && D>maximum){maximum=D;best={r,count,total};}
      }
      tables.push({x,P,w,Q,k,D_searched:[1,cap],largest_accepted_D:maximum,best,windowsChecked,reverseTests});
    }
  }
}
console.log(JSON.stringify({scope:'ordinary finite periods, one-half threshold and full independent k-subset enumeration for x<=7,D<=24',tables},null,2));
