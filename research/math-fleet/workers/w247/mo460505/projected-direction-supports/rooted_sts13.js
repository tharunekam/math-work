#!/usr/bin/env node
// The 12 non-root points are 0,...,11. The six rays through the root
// pair 2i with 2i+1. The 60 remaining physical pairs must each occur once.
function allRadialSteinerSystems(){
 const rows=[],triple=[],sign=[],cell=(a,b)=>12*Math.max(a,b)+Math.min(a,b),by=Array.from({length:144},()=>[]),physicalPairs=[];
 for(let b=0;b<12;b++)for(let a=0;a<b;a++)if((a>>1)!==(b>>1))physicalPairs.push(cell(a,b));
 const vertices=[]; let tag=0;for(let c=2;c<6;c++)for(let b=1;b<c;b++)for(let a=0;a<b;a++){for(let s=0;s<8;s++){const v=[2*a+(s&1),2*b+((s>>1)&1),2*c+((s>>2)&1)],t=[cell(v[0],v[1]),cell(v[0],v[2]),cell(v[1],v[2])],j=rows.length;vertices.push(v);rows.push(t);triple.push(tag);sign.push(s);for(const p of t)by[p].push(j);}tag++;}
 const live=new Uint8Array(rows.length).fill(1),open=new Uint8Array(144),count=Int8Array.from(by,a=>a.length),stack=[],trail=[],chosen=new Uint8Array(20),hist={};for(const p of physicalPairs)open[p]=1;let systems=0,nodes=0; const chosenRows = [], population = {}; 
 function unrootedProfile(){
  const lines=[], third=new Int8Array(169);
  for(let i=0;i<6;i++)lines.push([12,2*i,2*i+1]);
  for(const j of chosenRows)lines.push(vertices[j]);
  for(const [i,j,k] of lines){third[13*i+j]=third[13*j+i]=k;third[13*i+k]=third[13*k+i]=j;third[13*j+k]=third[13*k+j]=i;}
  const types=[0,0,0];for(let r=0;r<13;r++){let n=0;for(const [i,j,k] of lines)if(r!==i&&r!==j&&r!==k){const a=third[13*r+i],b=third[13*r+j],c=third[13*r+k];if(third[13*a+b]===c)n++;}if(n%2||n>4)throw Error('unexpected opposite pair count');types[n/2]++;}
  const k=types.join(',');population[k]=(population[k]||0)+1;
 }
 function restrict(r){const mark=trail.length;for(const p of rows[r]){open[p]=0;for(const j of by[p])if(live[j]){live[j]=0;trail.push(j);for(const q of rows[j])count[q]--;}}chosen[triple[r]]|=1<<sign[r];return mark;}
 function restore(r,mark){chosen[triple[r]]^=1<<sign[r];while(trail.length>mark){const k=trail.pop();live[k]=1;for(const q of rows[k])count[q]++;}for(const p of rows[r])open[p]=1;}
 function rec(level){nodes++;if(level===20){systems++;unrootedProfile();const z=[0,0,0,0,0,0];for(const mask of chosen){let s=[];for(let i=0;i<8;i++)if(mask&(1<<i))s.push(i);if(s.length===2)z[(s[0]^s[1])===7?2:3]++;else z[s.length===0?0:s.length===1?1:s.length===3?4:5]++;}const k=z.join(',');hist[k]=(hist[k]||0)+1;return;}
  let pivot=-1,min=100;for(const j of physicalPairs)if(open[j]&&count[j]<min){min=count[j];pivot=j;if(!min)return;}
  for(const r of by[pivot])if(live[r]){const t=restrict(r);chosenRows.push(r);rec(level+1);chosenRows.pop();restore(r,t);}
 }
 rec(0);return {systems,nodes,hist,population};
}

const enumerated = allRadialSteinerSystems();
const expected = {
  "systems": 115200,
  "nodes": 1070567,
  "hist": {
    "4,12,1,3,0,0": 30720,
    "6,8,2,4,0,0": 23040,
    "4,12,0,4,0,0": 46080,
    "6,8,0,6,0,0": 15360
  },
  "population": {
    "6,4,3": 99840,
    "13,0,0": 15360
  }
};
if (JSON.stringify(enumerated) !== JSON.stringify(expected)) {
  throw Error("rooted triple-system histogram does not match the receipt");
}
console.log(JSON.stringify(enumerated, null, 2));
