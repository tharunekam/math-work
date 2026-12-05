const fs=[];
function fibs(N){let x=0n,y=1n;for(let i=0;i<=N;i++){fs[i]=x;[x,y]=[y,x+y];}}
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){[a,b]=[b,a%b];}return a;}
function oddFactor(d){if(d===0n)return true;while(!(d&1n))d>>=1n;return d>1n;}
function primes(n){const p=[];for(let q=2;q<=n;q++)if(p.every(x=>x*x>q||q%x))p.push(q);return p;}
function mod(n,q){return ((n%q)+q)%q}
function check(k,b,brute){
 const v=12*k,qq=primes(18*k).filter(p=>p>=5);let odd=0,hit=0,fact=0,actual=0,comps=0,all3=0,tgt=fs[v]+fs[b]**2n;
 for(let s=0;s<=6*k;s++)for(let t=2;t<=3*k;t++){
   const a=fs[v]-fs[s],c=fs[b]**2n-fs[t]**2n,res=a+c;
   if(!(res&1n))continue;
   if(res<=3n)throw Error("nonpositive candidate");
   odd++;
   const h3=s%4===0&&((b%4===0)===(t%4===0));
   if(h3)all3++;
   const sector=s%2===0&&(b-t)%2===0;
   let predicted=h3;
   if(sector){
     fact++;
     const rank=qq.some(q=>(mod(s-v,q)===0||(s%4===2&&mod(s+v,q)===0))&&
                    (mod(t-b,q)===0||mod(t+b,q)===0));
     predicted ||= rank;
     if(brute){
       const d=gcd(a,c);
       if(oddFactor(d)!==predicted)throw Error(JSON.stringify({k,b,s,t,d:String(d),predicted}));
       if(predicted)actual++;
     }
   }
   if(predicted){hit++; if(brute&&c!==0n&&gcd(a,c)>=res)throw Error("improper common factor");}
 }
 return {k,b,odd,all3,fact,hit,actual:brute?actual:null,density:hit/odd}
}
function limiting(k,b,limit){
 let p0=1,p2=1;for(const q of primes(limit))if(q>=5){let nb=b%q?2:1,nk=k%q?2:1;p0*=1-nb/(q*q);p2*=1-nb*nk/(q*q);}
 return {cutoff:limit,p0:1-p0,p2:1-p2,density:(b%4===0?1:3)/16+(b%2===0?1-p0:0)/16+(1-p2)/8};
}
fibs(12*521);
const records=[[3,0],[4,2],[5,3],[6,4],[10,6],[11,9],[15,10],[16,11],[20,12],[21,13],[31,25],[32,36],[33,24],[37,29],[41,40],[45,42],[50,0],[52,52],[53,45],[57,58]].map(([k,b])=>check(k,b,true));
const aggregates=Object.fromEntries(['odd','fact','hit','actual','all3'].map(x=>[x,records.reduce((s,r)=>s+r[x],0)]));
const big=[check(131,5,false),check(132,4,false),check(133,2,false)].map(x=>({...x,predicted:limiting(x.k,x.b,20000)}));
const report={bruteForce:"exact multiprecision Fibonacci numbers and Euclidean gcd",records,aggregates,big};
console.log(JSON.stringify(report,null,2));
