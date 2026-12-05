"use strict";

// Run with node finite_group_programs.js. Group multiplication and rank are computed directly.
function d8Audit(){
  const els=Array.from({length:8},(_,i)=>i);
  // Element a+4b denotes rotation^a reflection^b.
  const mult=els.map(g=>els.map(h=>
    (((g&3)+((g&4)?-(h&3):(h&3))+4)&3) | ((g^h)&4)));
  const members=Array.from({length:256},(_,x)=>els.filter(i=>x&(1<<i)));
  function product(x,y){
    let out=0;for(const g of members[x])for(const h of members[y])out^=1<<mult[g][h];
    return out;
  }
  const I=Array.from({length:256},(_,i)=>i).filter(i=>members[i].length%2===0);
  let power=Array.from({length:256},(_,i)=>i);const dimensions=[];
  for(let d=0;d<=5;d++){
    dimensions.push(Math.log2(power.length));
    const span=new Set([0]);
    for(const a of power)for(const b of I){
      const v=product(a,b);if(!span.has(v))for(const u of [...span])span.add(u^v);
    }
    power=[...span];
  }
  if(dimensions.join()!=="8,7,5,3,1,0")throw Error("augmentation ideal powers");
  let wordCount=0,maxDegree=0;
  function check(program,n){
    const freq=Array.from({length:8},()=>new Uint8Array(1<<n));
    for(let x=0;x<(1<<n);x++){
      let h=0;for(const [i,a,b]of program)h=mult[h][(x&(1<<i))?b:a];
      freq[h][x]=1;
    }
    let deg=0;
    for(const row of freq){
      for(let i=0;i<n;i++)for(let x=0;x<row.length;x++)if(x&(1<<i))row[x]^=row[x^(1<<i)];
      for(let x=1;x<row.length;x++)if(row[x]){
        let w=x,d=0;while(w){w&=w-1;d++;}deg=Math.max(deg,d);
      }
    }
    if(deg>4)throw Error("D8 output exceeds degree four");
    maxDegree=Math.max(maxDegree,deg);wordCount++;return deg;
  }
  for(let w=0;w<4096;w++)check(Array.from({length:4},(_,i)=>[i,0,(w>>(3*i))&7]),4);
  let seed=0x58d80e;
  function next(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0;}
  for(let j=0;j<128;j++){
    const n=5+j%3,len=11+(j%23);
    check(Array.from({length:len},()=>[next()%n,next()%8,next()%8]),n);
  }
  const sharpProduct=[1,1,1,4].reduce((v,g)=>product(v,1^(1<<g)),1);
  if(sharpProduct!==255 || check([[0,0,1],[1,0,1],[2,0,1],[3,0,4]],4)!==4)
    throw Error("D8 sharpness");
  return {augmentation_power_dimensions:dimensions,nilpotency_index:5,
    programs_checked:wordCount,max_indicator_degree:maxDegree,fourth_product_basis_mask:sharpProduct};
}

function c3Barriers(){
  function pop(x){let n=0;while(x){x&=x-1;n++;}return n;}
  function rank(m,t){
    const N=1<<m, mons=Array.from({length:N},(_,i)=>i).filter(i=>pop(i)<=t);
    const basis=new Map(),bit=mons.map((_,i)=>1n<<BigInt(i));
    let rowCount=0;
    for(let x=0;x<N;x++)if(pop(x)%3===0){
      rowCount++;
      if(basis.size===mons.length)continue;
      let row=0n;for(let j=0;j<mons.length;j++)if((x&mons[j])===mons[j])row|=bit[j];
      while(row){
        const p=row & -row, prev=basis.get(p);
        if(prev===undefined){basis.set(p,row);break;}
        row^=prev;
      }
    }
    return {variables:m,degree:t,columns:mons.length,weight_zero_mod3_points:rowCount,rank:basis.size};
  }
  const results=[];
  for(const [m,t]of [[3,1],[4,1],[5,1],[5,2],[6,2],[7,2],[8,2],[9,2],[8,3],[9,3],[10,3],[11,3],[12,3]]) {
    const r=rank(m,t);
    if(m>=4*t && r.rank!==r.columns)throw Error("C3 one-sided degree barrier");
    results.push(r);
  }
  // Validate the four-coordinate identity for every distinguished position.
  for(let i=0;i<4;i++){
    let xor=0,terms=0;
    for(let u=0;u<16;u++)if(pop(u)===3 && (u & (1<<i))){xor^=u;terms++;}
    if(xor!==(1<<i) || terms!==3)throw Error("four-bit decomposition");
  }
  return results;
}

function s3Audit(){
  const group=[];
  for(let a=0;a<3;a++)for(let b=0;b<3;b++)if(a!==b)group.push([a,b,3-a-b]);
  const id=group.findIndex(g=>g.join()==="0,1,2");
  const mult=group.map(g=>group.map(h=>group.findIndex(p=>p.every((v,i)=>g[h[i]]===v))));
  const inv=group.map((_,i)=>group.findIndex((_,j)=>mult[i][j]===id));
  const trans=group.findIndex(g=>g.join()==="1,0,2"),other=group.findIndex(g=>g.join()==="0,2,1");
  const inverse=w=>[...w].reverse().map(([i,a,b])=>[i,inv[a],inv[b]]);
  const comm=(a,b)=>[...a,...b,...inverse(a),...inverse(b)];
  function atom(n,mask){
    const lit=(i,t)=>(mask&(1<<i))?[[i,id,t]]:[[i,t,id]];
    let w=comm(lit(0,trans),lit(1,other));
    for(let i=2;i<n;i++)w=comm(w,lit(i,trans));
    return w;
  }
  return [3,4].map(n=>{
    const N=1<<n,vs=Array.from({length:N},(_,i)=>i);
    const words=vs.map(mask=>atom(n,mask));
    const values=words.map((w,mask)=>vs.map(x=>{
      let g=id;for(const [i,a,b]of w)g=mult[g][(x&(1<<i))?b:a];
      if((g!==id)!==(x===mask))throw Error("S3 delta word");
      if(g!==id && (mult[mult[g][g]][g]!==id || mult[g][g]===id))throw Error("not a 3-cycle");
      return g;
    }));
    const tables=1<<N, states=new Uint8Array(tables*N);
    if(id!==0)states.fill(id,0,N);
    for(let truth=1;truth<tables;truth++){
      const atomId=31-Math.clz32(truth),prev=truth^(1<<atomId);
      // Multiplication evaluates concatenation of the actual delta words in increasing label order.
      for(const x of vs){
        const h=mult[states[prev*N+x]][values[atomId][x]];
        states[truth*N+x]=h;
        if((h!==id)!==!!(truth&(1<<x)))throw Error("S3 Boolean program");
      }
    }
    return {variables:n,delta_words:words.length,gates_per_delta:words[0].length,
      truth_tables:tables,group_value_tests:tables*N};
  });
}

console.log(JSON.stringify({D8:d8Audit(),C3:c3Barriers(),S3:s3Audit()},null,2));
