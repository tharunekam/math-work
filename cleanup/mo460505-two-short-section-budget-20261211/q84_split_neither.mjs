// W102 conditional q84 split neither-labelled residual. See Q84-SPLIT-NEITHER.md.
function splitNeither(){
 const V=[];const norm=v=>{let a=v.find(x=>x!==0);return a===2?v.map(x=>2*x%3):v};const enc=v=>v.reduce((s,x,i)=>s+x*3**i,0);const id=new Map();
 for(let n=1;n<243;n++){let v=Array.from({length:5},(_,i)=>Math.floor(n/3**i)%3);if(v.find(x=>x!==0)===1){id.set(n,V.length);V.push(v)}}
 const idx=v=>id.get(enc(norm(v))),dot=(v,w)=>v.reduce((s,x,i)=>s+x*w[i],0)%3;
 const H=V.map(v=>{let h=[0,0,0,0];V.forEach((w,i)=>{if(!dot(v,w))h[i>>>5]|=1<<(i&31)});return h});
 const pop=x=>{x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24};
 if(V.length!==121||H.some(h=>h.reduce((s,x)=>s+pop(x),0)!==40))throw Error("projective hyperplanes");
 const rays=V.map((v,q)=>{let list=[],at=Array(121).fill(-1);for(let j=0;j<121;j++)if(j!==q&&at[j]<0){let w=V[j],line=[j,idx(v.map((x,i)=>(x+w[i])%3)),idx(v.map((x,i)=>(2*x+w[i])%3))].sort((a,b)=>a-b);if(new Set(line).size!==3||line.some(x=>x===undefined||x===q||at[x]>=0))throw Error("line");for(let x of line)at[x]=list.length;list.push(line)}if(list.length!==40||at.filter(x=>x<0).length!==1)throw Error("rays");return{list,at}});
 const xor=(a,b)=>a.map((x,i)=>x^b[i]);const out=[];
 for(let rank of [3,4]){
  let A=[];for(let d of [[0,1,0,0,0],[0,0,1,0,0],rank===3?[0,1,1,0,0]:[0,0,0,1,0]])for(let j=0;j<3;j++){let v=d.slice();v[0]=j;A.push(idx(v))}
  const aset=new Set(A),row={rank,triples:0,secondPencils:0,withB:0,size60:0,named:0,examples:[]};
  for(let i=0;i<9;i++)for(let j=i+1;j<9;j++)for(let k=j+1;k<9;k++){
   let R=[A[i],A[j],A[k]],rs=new Set(R),S=A.filter(x=>!rs.has(x)),sbase=S.reduce((a,x)=>xor(a,H[x]),[0,0,0,0]);row.triples++;
   for(let q=0;q<121;q++){if(rs.has(q))continue;let {list,at}=rays[q],needed=[...new Set(R.map(x=>at[x]))];
    if(needed.some(r=>list[r].some(x=>aset.has(x)&&!rs.has(x))))continue;
    let free=list.map((_,i)=>i).filter(i=>!needed.includes(i)&&list[i].every(x=>!aset.has(x)));
    function test(dirs){let T=dirs.flatMap(r=>list[r]).filter(x=>!rs.has(x));if(T.length!==6)throw Error("T");row.secondPencils++;let used=new Set([...A,...T]);let base=T.reduce((a,x)=>xor(a,H[x]),sbase);for(let b=0;b<121;b++)if(!used.has(b)){row.withB++;let h=H[b],a=base[0]^h[0],c=base[1]^h[1],d=base[2]^h[2],e=base[3]^h[3];if(pop(a)+pop(c)+pop(d)+pop(e)!==60)continue;row.size60++;const slice=x=>pop(a&H[x][0])+pop(c&H[x][1])+pop(d&H[x][2])+pop(e&H[x][3]);if(slice(b)!==24||!R.every(x=>slice(x)===27)||!S.every(x=>slice(x)===18)||!T.every(x=>slice(x)===18))continue;row.named++;if(row.examples.length<5)row.examples.push({R,S,T,b,q})}}
    if(needed.length===3)test(needed);else if(needed.length===2)for(let a of free)test([...needed,a]);else if(needed.length===1)for(let i=0;i<free.length;i++)for(let j=i+1;j<free.length;j++)test([...needed,free[i],free[j]]);else throw Error("missing");
   }
  }out.push(row);
 }return out;
}
const result=splitNeither();
console.log(JSON.stringify(result,null,2));
if(result.some(x=>x.named))throw Error('unexpected survivor');
