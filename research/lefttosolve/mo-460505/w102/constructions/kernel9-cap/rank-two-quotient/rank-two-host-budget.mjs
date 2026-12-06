// Exact independent host-budget replay. Run node rank-two-host-budget.mjs.
function replay(){
 const assert=(p,m)=>{if(!p)throw Error(m)};
 const mod=x=>(x%3+3)%3, mul=(a,b)=>mod(a%3*(b%3)-Math.floor(a/3)*Math.floor(b/3))+3*mod(a%3*Math.floor(b/3)+Math.floor(a/3)*(b%3)), neg=a=>mod(-a%3)+3*mod(-Math.floor(a/3)), add=(a,b)=>mod(a%3+b%3)+3*mod(Math.floor(a/3)+Math.floor(b/3)), tr=a=>mod(2*(a%3));
 const pow=(a,n)=>{let b=1;while(n--)b=mul(b,a);return b};
 const P=Array.from({length:4},(_,i)=>Math.min(pow(4,i),neg(pow(4,i))));assert(new Set(P).size===4,"P");
 const Qid=[],keys=[[],[]];
 for(let g=0;g<4;g++)for(let t=0;t<4;t++){
  const w=P[g],z=P[t],u=mul(w,z),q=mul(mul(w,w),z),i=4*g+t;
  Qid[i]=P.indexOf(Math.min(q,neg(q)));assert(Qid[i]===(2*g+t)%4,"index");
  for(let gamma=0;gamma<2;gamma++){let r=gamma*tr(mul(w,pow(z,3)));let k=P.indexOf(u);if(k<0){k=P.indexOf(neg(u));r=mod(-r)} keys[gamma][i]=3*k+r;}
  for(let v=0;v<9;v++)assert((tr(mul(v,add(pow(z,3),neg(mul(mul(w,w),z)))))===0)===(g===t||[0,w,neg(w)].includes(v)),"trace");
 }
 const pop=x=>{let n=0;for(;x;x&=x-1)n++;return n};
 const output=[];
 for(let gamma=0;gamma<2;gamma++){
  const profiles=new Set(),patterns=new Set();let count=0;
  for(let qmask=0;qmask<16;qmask++){
   const j=pop(qmask);if(j>2)continue;
   let allowed=0;for(let i=0;i<16;i++)if(qmask>>Qid[i]&1)allowed|=1<<i;
   for(let mask=allowed;;mask=(mask-1)&allowed){
    const A=pop(mask);if(A%3===0){
     const row=[0,0,0,0],col=[0,0,0,0],aq=[0,0,0,0],seen=new Set();
     for(let i=0;i<16;i++)if(mask>>i&1){row[i>>2]++;col[i&3]++;aq[Qid[i]]++;seen.add(keys[gamma][i]);}
     if(seen.size===A){
      const visit=(q,WJ)=>{if(q<4){if(qmask>>q&1){for(let w=aq[q];w<=12;w+=3)visit(q+1,WJ+w)}else visit(q+1,WJ);return}
       if(WJ%3!==0)return;
       if(gamma===0?WJ%9!==6:row.some((r,g)=>mod(WJ/3+1-col[g]-r+((mask>>(5*g))&1))!==0))return;
       for(let WH=0;WH<=27;WH+=9)if(WH>=3*A&&WH>=WJ&&WH-WJ<=12*(4-j)){
         profiles.add([j,WJ,A,WH].join(","));patterns.add([qmask,mask].join(","));count++;
       }
      };visit(0,0);
     }
    }
    if(mask===0)break;
   }
  }
  const rows=[...profiles].map(s=>s.split(",").map(Number)).sort((a,b)=>{for(let i=0;i<4;i++)if(a[i]!==b[i])return a[i]-b[i];return 0});
  assert(!rows.some(r=>r[0]===0),"j=0");
  assert(rows.every(r=>r[0]!==1||r[1]===6),"j=1 weight");
  assert(gamma===0||rows.every(r=>r[0]!==1||r[2]===0),"j=1 gamma1 stable");
  assert(rows.every(r=>r[2]<=3),"at most three stabilized orbits");
  assert(rows.length===(gamma===0?18:14)&&count===(gamma===0?2616:224)&&patterns.size===(gamma===0?218:18),"counts");
  output.push({gamma,rows,count,patterns:patterns.size});
 }
 return output;
}
console.log(JSON.stringify(replay(),null,2));
