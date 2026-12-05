// Exact integer replay; no external packages.
function replay() {
 const pc=x=>{let s=0;while(x){x&=x-1n;s++}return s};
 const ok=(x,m)=>{if(!x)throw Error(m)};
 function cube(n){
  const edges=[],faces=[],idx=new Map();
  for(let i=0;i<n;i++)for(let x=0;x<1<<n;x++)if(!(x>>i&1)){idx.set(i+":"+x,edges.length);edges.push([i,x]);}
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<1<<n;x++)if(!(x>>i&1)&&!(x>>j&1)){
   const es=[idx.get(i+":"+x),idx.get(i+":"+(x|1<<j)),idx.get(j+":"+x),idx.get(j+":"+(x|1<<i))];
   faces.push(es.reduce((s,e)=>s|1n<<BigInt(e),0n));
  }
  const sf=h=>faces.every(f=>(h&f)!==f);
  const em=h=>faces.filter(f=>!(h&f)).length;
  const bits=h=>edges.map((_,k)=>k).filter(k=>h>>BigInt(k)&1n);
  return {n,edges,faces,idx,sf,em,bits};
 }
 function run(c, pairs, max){
  const s={n:c.n,pairs:0,selectedWitnessGraphs:0,matchChecks:0,componentChecks:0,variants:0,expectationChecks:0,secondaryChecks:0,largestExactProduct:0,nontrivialExactProducts:0,maximumSelectionCount:0};
  for(const [H,J] of pairs){
   const A=H&~J,B=J&~H,C=H&J,U=H|J,as=c.bits(A),bs=c.bits(B);
   const dH=max-pc(H),dJ=max-pc(J);
   const lists=c.faces.filter(f=>(U&f)===f).map(f=>{let v=[];for(const a of c.bits(f&A))for(const b of c.bits(f&B))v.push([a,b]);ok(v.length,"one color absent");return v;});
   const num=lists.reduce((p,v)=>p*v.length,1);s.maximumSelectionCount=Math.max(s.maximumSelectionCount,num);s.pairs++;
   // Enumerate small products exactly; use 32 deterministic diverse choices on large products.
   const choices=num<=256?Array.from({length:num},(_,k)=>k):Array.from({length:32},(_,k)=>Math.floor(k*(num-1)/31));
   for(let choice of choices){
    const sel=lists.map(v=>{const e=v[choice%v.length];choice=Math.floor(choice/v.length);return e;});
    const adj=new Map(bs.map(b=>[b,[]]));
    const parent=Array.from({length:c.edges.length},(_,i)=>i);
    const root=x=>{while(parent[x]!==x)x=parent[x];return x;};
    for(const [a,b] of sel){adj.get(b).push(a);parent[root(b)]=root(a);}
    const m=new Map();
    function aug(b,seen){for(const a of adj.get(b)){if(seen.has(a))continue;seen.add(a);if(!m.has(a)||aug(m.get(a),seen)){m.set(a,b);return true;}}return false;}
    for(const b of bs)aug(b,new Set());
    ok(bs.length-m.size<=dH&&as.length-m.size<=dJ,"Hall deficit");
    s.matchChecks++;s.selectedWitnessGraphs++;
    const comp=new Map();
    for(const e of [...as,...bs]){const r=root(e);comp.set(r,(comp.get(r)||0n)|1n<<BigInt(e));}
    const masks=[...comp.values()];let gainH=0,gainJ=0;
    for(const mask of masks){const g=pc(mask&B)-pc(mask&A);gainH+=Math.max(0,g);gainJ+=Math.max(0,-g);}
    ok(gainH<=dH&&gainJ<=dJ,"component deficit");
    const best=H^(masks.filter(k=>pc(k&B)>pc(k&A)).reduce((p,k)=>p|k,0n));
    ok(c.sf(best)&&pc(best)===pc(H)+gainH,"actual improving component union");
    s.componentChecks++;
    if(dH||dJ)continue;
    ok(masks.every(k=>pc(k&A)===pc(k&B)),"exact balance");
    const total=2**masks.length;
    s.largestExactProduct=Math.max(s.largestExactProduct,total);
    if(masks.length>=2)s.nontrivialExactProducts++;
    let pred=0,oneSideBenefit=0,mixedPenalty=0;
    for(const f of c.faces){
     if(f&C)continue;
     let r=0,conflict=false;
     for(const k of masks){const a=!!(f&A&k),b=!!(f&B&k);if(a&&b)conflict=true;if(a||b)r++;}
     if(conflict)continue;
     const weight=2**(masks.length-r);
     pred+=weight;
     if((f&A)&&(f&B))mixedPenalty+=weight;
     else if(f&U)oneSideBenefit+=total/2-weight;
    }
    let actual=0,min=Infinity;
    for(let v=0;v<total;v++){
     let K=H;
     masks.forEach((k,i)=>{if(Math.floor(v/2**i)%2)K^=k;});
     ok(c.sf(K)&&pc(K)===max,"bad exact exchange variant");
     const e=c.em(K);actual+=e;min=Math.min(min,e);s.variants++;
    }
    ok(actual===pred,"empty expectation");
    ok(actual-(c.em(H)+c.em(J))*total/2===mixedPenalty-oneSideBenefit,"secondary identity");
    s.expectationChecks++;
    if(c.em(H)===0&&c.em(J)===0){ok(mixedPenalty>=oneSideBenefit,"secondary minimizer bound");s.secondaryChecks++;}
   }
  }
  return s;
 }
 const c3=cube(3),valid3=[];
 for(let h=0n;h<4096n;h++)if(c3.sf(h))valid3.push(h);
 const M3=valid3.filter(h=>pc(h)===9),N3=valid3.filter(h=>pc(h)>=8);
 ok(M3.length>0&&valid3.every(h=>pc(h)<=9),"Q3 maximum");
 const p3=[];for(const h of M3)for(const j of N3)p3.push([h,j]);
 for(const j of valid3)p3.push([M3[0],j]);
 const c4=cube(4),all=(1n<<32n)-1n,M4=[];
 function pm(rem,missing){
  if(!rem){const h=all&~missing;if(c4.sf(h))M4.push(h);return;}
  let x=0;while(!(rem>>x&1))x++;
  for(let j=0;j<4;j++){const y=x^(1<<j);if(rem>>y&1)pm(rem&~(1<<x)&~(1<<y),missing|1n<<BigInt(c4.idx.get(j+":"+Math.min(x,y))));}
 }
 pm(65535,0n);
 ok(M4.length===8,"Q4 complement matchings");
 // Every Q4 maximum must have 24 edges; direct face bound gives this upper bound.
 const p4=[];for(const h of M4)for(const j of M4){p4.push([h,j]);for(const e of c4.bits(j))p4.push([h,j&~(1n<<BigInt(e))]);}
 return {q3Maxima:M3.length,q4Maxima:M4.length,results:[run(c3,p3,9),run(c4,p4,24)]};
}
console.log(JSON.stringify(replay(),null,2));
