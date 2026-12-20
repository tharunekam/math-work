function audit(){
 const limit=12000;
 const prime=Array(limit+1).fill(true);prime[0]=prime[1]=false;
 for(let i=2;i*i<=limit;i++)if(prime[i])for(let j=i*i;j<=limit;j+=i)prime[j]=false;
 const ok=(b,msg)=>{if(!b)throw Error(msg)};
 const result={limit,primeFields:0,normRepresentations:0,orbitTriples:0,firstThresholdChecks:0,threeNormFormulaChecks:0,fullPairFormulaChecks:0,extraEqualityLengths:0,maxFirstThreshold:0,example:null};
 for(let p=7;p<=limit;p+=6){if(!prime[p])continue;
  const h=(p-1)/2, n=Math.floor(Math.sqrt(p)), reps=[];
  for(let a=1;a<=n;a++)for(let b=a+1;b<=n;b++)if(a*a+a*b+b*b===p)reps.push([a,b]);
  ok(reps.length===1,`norm ${p}`);const [a,b]=reps[0];result.normRepresentations++;
  let z=2;while((z*z+z+1)%p!==0)z++;
  const f=x=>{let v=((x%p)+p)%p;return Math.min(v,p-v)};
  const seen=new Uint8Array(h+1),delta=new Int32Array(h+2);let first=h;
  for(let i=1;i<=h;i++)if(!seen[i]){const t=[i,f(i*z),f(f(i*z)*z)].sort((x,y)=>x-y);ok(new Set(t).size===3,`orbit ${p}`);for(const x of t){ok(!seen[x],`disjoint ${p}`);seen[x]=1}delta[t[1]]++;delta[t[2]]--;first=Math.min(first,t[1]);result.orbitTriples++}
  ok(first===b,`first ${p}`);result.firstThresholdChecks++;
  result.maxFirstThreshold=Math.max(result.maxFirstThreshold,b);
  const pairs=[[a,b],[b-a,2*a+b],[2*a,2*b]];
  let E=0;const small=p<=300?new Int32Array(h+2):null;
  if(small)for(let x=1;x<=h;x++)for(let y=x+1;y<=h;y++)if((x*x+x*y+y*y)%p===0){const c=f(x+y);if(c>y){small[y]++;small[c]--}}
  let smallE=0;
  for(let L=0;L<=h;L++){
    E+=delta[L];if(small){smallE+=small[L];ok(E===smallE,`pair formula ${p},${L}`);result.fullPairFormulaChecks++}
    if(3*L*L<7*p){let predicted=0;for(const [x,y] of pairs)if(y<=L&&L<x+y&&x+y<p-L)predicted++;ok(E===predicted,`three norms ${p},${L}: ${E} ${predicted}`);result.threeNormFormulaChecks++;if(L>=b&&L<h&&E===0)result.extraEqualityLengths++}
  }
  if(p===9973)result.example={p,a,b,firstInterval:[b,a+b-1]};
  result.primeFields++;
 }
 return result;
}
console.log(JSON.stringify(audit(), null, 2));
