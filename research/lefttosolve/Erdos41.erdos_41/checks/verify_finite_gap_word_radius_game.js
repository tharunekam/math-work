"use strict";
function insist(value,why){if(!value)throw Error(why);}
const cmp=(a,b)=>a<b?-1:a>b?1:0;
const sorted=xs=>[...xs].sort(cmp);
function b3(row){
  const sums=new Set();
  for(let i=0;i<row.length;i++)for(let j=i;j<row.length;j++)for(let k=j;k<row.length;k++){
    const sum=row[i]+row[j]+row[k];if(sums.has(sum))return false;sums.add(sum);
  }
  return true;
}
function ranges(row,h,m){
  const events=new Map();
  for(const a of row)for(const [x,v] of [[a-h,1],[a+h+1n,-1]])events.set(x,(events.get(x)||0)+v);
  let level=0,start=0n;const result=[];
  for(const x of sorted(events.keys())){
    const next=level+events.get(x);
    if(level<m&&next>=m)start=x;
    if(level>=m&&next<m)result.push([start,x-1n]);level=next;
  }
  return result;
}
function profiles(row,radii,quotas){
  const all=radii.map((h,i)=>ranges(row,h,quotas[i]));
  const ends=sorted(new Set(all.flat().flatMap(([lo,hi])=>[lo,hi+1n]))),seen=new Set([0]);
  for(const y of ends){
    let mask=0;all.forEach((rs,j)=>{if(rs.some(([lo,hi])=>lo<=y&&y<=hi))mask|=1<<j;});seen.add(mask);
  }
  return sorted(seen);
}
function gapComponents(row,T){
  const D=new Set();for(const x of row)for(const y of row)if(x>y&&x-y<=2n*T)D.add(x-y);
  const verts=sorted([...D].filter(d=>d<=T&&![...D].some(e=>e<d&&D.has(d-e))));
  const nb=new Map(verts.map(v=>[v,verts.filter(w=>v!==w&&D.has(v+w))]));
  const seen=new Set(),out=[];
  for(const start of verts)if(nb.get(start).length<=1&&!seen.has(start)){
    let v=start;const piece=[0n];
    while(v!==undefined){
      insist(!seen.has(v),"cyclic gap graph");seen.add(v);piece.push(piece[piece.length-1]+v);
      v=nb.get(v).find(z=>!seen.has(z));
    }out.push(piece);
  }
  insist(verts.every(v=>seen.has(v)&&nb.get(v).length<=2),"unseen atom or branch");
  return out;
}
function check(row,hs,ns){
  const expected=profiles(row,hs,ns);
  const fromWord=sorted(new Set([0,...gapComponents(row,2n*hs[hs.length-1]).flatMap(v=>profiles(v,hs,ns))]));
  insist(JSON.stringify(expected)===JSON.stringify(fromWord),"gap word reconstruction");
  return expected;
}
function compress(row,hs,ns){
  let pieces=[];
  for(let j=0;j<hs.length;j++)for(const [lo,hi] of ranges(row,hs[j],ns[j]))pieces.push([lo-hs[j],hi+hs[j],j]);
  pieces.sort((a,b)=>cmp(a[0],b[0]));const merged=[];
  for(const [lo,hi,j] of pieces){
    const last=merged[merged.length-1];
    if(!last||last[1]<lo)merged.push([lo,hi,j]);
    else{if(hi>last[1])last[1]=hi;last[2]=Math.max(last[2],j);}
  }
  const counts=new Array(hs.length).fill(0);
  const blocks=merged.map(([lo,hi,j])=>{
    const sites=row.filter(x=>lo<=x&&x<=hi).sort(cmp);
    const data=sites.map(x=>x-sites[0]);return {j,t:++counts[j],data};
  });
  if(!blocks.length)return {output:[],counts};
  const biggest=blocks.reduce((v,z)=>z.data[z.data.length-1]/hs[z.j]+1n>v?z.data[z.data.length-1]/hs[z.j]+1n:v,1n);
  const K=13n*biggest,raw=blocks.map(z=>z.data.map(x=>K*4n**BigInt(z.t)*hs[z.j]+x));
  const max=raw.flat().reduce((a,b)=>a>b?a:b),M=3n*max+2n*hs[hs.length-1]+2n;
  let p=3;while(p<blocks.length||Array.from({length:Math.max(0,Math.floor(Math.sqrt(p))-1)},(_,i)=>i+2).some(x=>p%x===0))p++;
  const output=raw.flatMap((g,i)=>g.map(x=>x+M*BigInt(2*p*i+(i*i)%p)));
  return {output,counts};
}
function suite(){
  let parents=0,games=0;
  const configs=[[[1n,2n,4n],[2,2,3]],[[1n,3n,6n],[2,3,4]],[[2n,4n,7n],[2,3,4]],[[1n,2n,6n],[2,3,3]]];
  for(let mask=1;mask<8192;mask++){
    const x=Array.from({length:13},(_,i)=>BigInt(i)).filter((_,j)=>(mask&(1<<j))!==0);
    if(!b3(x))continue;parents++;for(const [h,n] of configs){check(x,h,n);games++;}
  }
  const radii=[1000n,1000000n,1000000000n],quotas=[2,3,4],G=10n**22n;
  let tests=0,triples=0,profilesChecked=0;
  const patterns=[[0,571],[0,127,226000],[0,90713,665001],[0,800,100002,240000001],[0,150001,18000001,320000171]];
  for(let seed=1n;seed<=24n;seed++){
    const row=[];
    patterns.forEach((pat,i)=>pat.forEach((u,k)=>{
      let x=BigInt(i+1)*G+BigInt(u)+((seed*BigInt(k+2)**3n+BigInt(i)*91n)%97n);
      while(!b3([...row,x]))x++;row.push(x);
    }));
    const orig=check(row,radii,quotas);
    const {output,counts}=compress(row,radii,quotas);
    insist(counts.filter(x=>x>0).length===3&&counts.some(x=>x>=2),"missing simultaneous component slots");
    insist(b3(output),"physical output fails B3");
    const copied=profiles(output,radii,quotas);
    insist(JSON.stringify(orig)===JSON.stringify(copied),"lost or added a centre profile");
    tests++;triples+=output.length*(output.length+1)*(output.length+2)/6;profilesChecked+=orig.length;
  }
  return {parents,games,plantedParents:tests,encodedTriples:triples,plantedProfiles:profilesChecked};
}
console.log(JSON.stringify(suite(),null,2));
