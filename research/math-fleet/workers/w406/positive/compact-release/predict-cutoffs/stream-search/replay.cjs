"use strict";
function canonicalNumerics(comp) {
 const nat=BigInt,lo2=n=>BigInt(n.toString(2).length-1),ceil=(a,b)=>(a+b-1n)/b;
 const le=(a,b)=>a.q<b.q?-1:a.q>b.q?1:0, ex=q=>q===23n||q===137n||q===547n;
 const ctr={rank_lookups:0,rank_candidates:0,price_lookups:0,price_candidates:0,budget_tests:0};
 function sets(xs,H,j,fn){
   function visit(i,p,mask,ids){
     if(i===xs.length){fn(p,mask,ids);return}
     visit(i+1,p,mask,ids);if(2n*p*xs[i]-1n<=H)visit(i+1,p*xs[i],mask|(1<<i),[...ids,i]);
   }
   visit(0,3n**BigInt(j),0,[]);
 }
 function* rankStream(b,c,H,xs){
   yield b+1n;ctr.rank_lookups++;
   const first=[],added=[];let left=0,right=0,found=0;
   for(let j=0;j<=c;j++)sets(xs,H,j,p=>{const v=2n*p,t=v*(1n<<lo2((b+1n+v)/v));const q=(t<=b+1n?2n*t:t)-1n;if(q<=H)first.push(q)});
   first.sort((a,b)=>a<b?-1:a>b?1:0);let fuel=128*(first.length+1);
   while(fuel-->0&&(left<first.length||right<added.length)){
     const q=right>=added.length||(left<first.length&&first[left]<=added[right])?first[left++]:added[right++];
     if(2n*q+1n<=H)added.push(2n*q+1n);
     ctr.rank_candidates++;if(!ex(q)&&!comp(q)){yield q+1n;found++}
   }
 }
 function ranks(b,c,H,xs,n){
   const out=[],it=rankStream(b,c,H,xs);
   for(let j=0;j<=n;j++){const step=it.next();out.push(step.done?H:step.value)}
   return out;
 }
 function necessary(xs,z,H,M){
   const target=2n*M,floor=ceil(target,H-1n);let total=0n;
   for(const factor of xs){const v=2n*factor,t=v*(1n<<lo2(ceil(z+1n,v)));let value=t<=z?2n*t:t,amount=floor;
     for(let k=0;k<128;k++){const q=value-1n;if(q>H||target<=floor*(q-1n))break;
       ctr.singleton_candidates=(ctr.singleton_candidates??0)+1;
       if(!comp(q)){amount=ceil(target,q-1n);break}
       value*=2n;
     }
     total+=amount;
   }
   return total;
 }
 function prices(xs,c,z,H,M,mode,literal){
   ctr.price_lookups++;const target=2n*M,lo=ceil(target,H-1n),a=xs.map(()=>lo);let rate=lo;
   if(literal){
     const ordered=[...xs].sort((a,b)=>a<b?-1:a>b?1:0);let offset=c?1:0;
     return [c?lo+literal[0]:lo,...xs.map(f=>lo+literal[offset+ordered.indexOf(f)])];
   }
   if(mode===1)mode=3;
   const groups=[],more=[];
   for(let j=0;j<=c;j++)sets(xs,H,j,(p,_,ids)=>{
     if(!ids.length&&!j)return;
     const v=2n*p,t=v*(1n<<lo2(ceil(z+1n,v)));
     let q=(t<=z?2n*t:t)-1n;const num=BigInt(j+ids.length);
     if(c){let f=128;while(q<=H&&target>num*lo*(q-1n)&&f-->0){if(!comp(q))break;q=2n*q+1n}if(f<0)return}
     if(q<=H&&target>num*lo*(q-1n))groups.push({q,ids,j,num});
   });
   groups.sort(le);let l=0,k=0,fuel=128*groups.length+1;
   while(fuel-->0&&(l<groups.length||k<more.length)){
    const t=k>=more.length||(l<groups.length&&groups[l].q<=more[k].q)?groups[l++]:more[k++];
    ctr.price_candidates++;const {q,ids,j,num}=t,s=ids.reduce((s,i)=>s+a[i],BigInt(j)*rate);
    if(target<=s*(q-1n))continue;
    if(!c&&comp(q)){const nq=2n*q+1n;if(nq<=H)more.push({...t,q:nq});continue}
    const need=ceil(target,q-1n);
    if(mode===0){const h=ceil(need,num);if(j&&rate<h)rate=h;for(const i of ids)if(a[i]<h)a[i]=h}
    else if(mode===4){const h=ceil(need-s,num);if(j)rate+=h;for(const i of ids)a[i]+=h}
    else if(mode===5&&j||!ids.length)rate+=ceil(need-s,BigInt(j));
    else{const big=mode===3||mode===5;const i=ids.reduce((v,k)=>(big?xs[k]>xs[v]:xs[k]<xs[v])?k:v);a[i]+=need-s}
   }
   return [rate,...a];
 }
 function budget(c,D,K,z,H,M,p){
   ctr.budget_tests++;
   const e=[7,13,17,19,31,61,89].find(v=>(1n<<BigInt(v))-1n>=z)??89,t0=6n*z-1n,t1=H<t0?H:t0,t=t1>2097153n?t1:2097153n,v=3n*((1n<<BigInt(e))-2n),w=1n<<100n,A=p.slice(1).reduce((r,k)=>r+k,BigInt(c)*p[0]);
   return ((v+8n*t)*M+A*t*v)*(2n*K)*w+D*t*v*M*w+t*v*M*(2n*K)<t*v*M*(2n*K)*w;
 }
 return {ranks,rankStream,necessary,prices,budget,ctr};
}
function auditDelivery(reader, originalRanks, ar, N, limit=369516) {
 const map=new Map(originalRanks.selected);let args;reader.observe=(st,parent,obj)=>{args=obj};
 const stack=[[{level:45,b:47,c:1,D:"268435456",X:[13,19,31,43,47]},null,[13n,19n,31n,43n,47n]]];
 const stats={nodes:0,priced:0,recorded:0,exact_cutoffs:0,exact_prices:0,positive_prices:0};let samples=[],mismatch=0;
 while(stack.length&&stats.nodes<limit){
  const [st,parent,xs]=stack.pop();args=null;const old=reader.step(st,parent);const preorder=stats.nodes++;if(old.terminal)continue;stats.priced++;
  const {b,H,scale,mode,literal,twice}=args,D=BigInt(st.D),idx=reader.index-1,tag=map.get(idx);let z,prices;
  if(tag!==undefined){
   stats.recorded++;z=tag===0?b+1n:tag===1?H:tag===2?BigInt(parent):N.ranks(b,st.c,H,xs,tag-2)[tag-2];
   prices=N.prices(xs,st.c,z,H,scale,mode,literal);
  }else{
   if(st.c||literal)throw Error("Explicit price state omitted");
   let accepted=false;const choices=N.rankStream(b,0,H,xs);
   for(let j=0;j<=12;j++){
    const point=choices.next();if(point.done)break;
    z=point.value;const min=N.necessary(xs,z,H,scale);
    if(!N.budget(0,D,twice/2n,z,H,scale,[0n,min]))continue;
    prices=N.prices(xs,0,z,H,scale,mode,null);
    if(N.budget(0,D,twice/2n,z,H,scale,prices)){accepted=true;break}
   }
   if(!accepted){z=b+1n;prices=N.prices(xs,0,z,H,scale,mode,null)}
  }
  const order=new Map(st.X.map((x,i)=>[String(x),i]));const oldPrices=[BigInt(old.rate),...xs.map(k=>BigInt(old.costs[order.get(String(k))]))];
  const eqz=z===BigInt(old.z),eqp=prices.map(String).join()===oldPrices.map(String).join();
  if(eqz)stats.exact_cutoffs++;if(eqp)stats.exact_prices++;if(st.c)stats.positive_prices++;
  if(!eqz||!eqp){
   mismatch++;if(samples.length<24)samples.push({preorder,idx,tag:tag??null,state:st,native_order:xs.map(String),original:[String(old.z),oldPrices.map(String)],delivery:[String(z),prices.map(String)]});
  }
  const expected=st.c?old.children.map(ch=>[BigInt(ch.b),BigInt(ch.D),ch.X.map(BigInt)]):ar.successor(BigInt(st.b),D,xs,BigInt(old.z)),children=new Map(expected.map(k=>[String(k[0]),k]));
  if(children.size!==old.children.length)throw Error('Live native support changed');
  for(let j=old.children.length-1;j>=0;j--){const ch=old.children[j],k=children.get(String(ch.b));if(!k||k[1]!==BigInt(ch.D))throw Error('Wrong live child');stack.push([ch,old.z,k[2]])}
 }
 return {stats,source_numeric_evaluations:N.ctr,classifier:ar.metrics,mismatch,samples,position:reader.position()};
}
module.exports={canonicalNumerics,auditDelivery};
