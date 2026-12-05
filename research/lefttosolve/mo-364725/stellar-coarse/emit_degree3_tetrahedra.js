function reflectionTorus() {
 const d=3,b=3*d,rim=i=>i+3,ctr=i=>i+b+3,tip=2*b+3;
 const simplices=[new Map(),new Map(),new Map()];
 function triangle(a,b,c) {
   for(let mask=1;mask<8;mask++){
     const f=[a,b,c].filter((_,i)=>mask>>i&1).sort((x,y)=>x-y);
     simplices[f.length-1].set(f.join(),f);
   }
 }
 for(let i=0;i<b;i++){
   const j=(i+1)%b,strip=[i%3,j%3,rim(j),rim(i)];
   for(let k=0;k<4;k++)triangle(ctr(i),strip[k],strip[(k+1)%4]);
   triangle(tip,rim(i),rim(j));
 }
 const face=simplices.flatMap(m=>[...m.values()].sort((u,v)=>{
   for(let i=0;i<u.length;i++){if(u[i]!==v[i])return u[i]-v[i];}return 0;
 }));
 const m=face.length,tid=face.findIndex(f=>f.length===1&&f[0]===tip);
 const iid=new Map(face.map((s,i)=>[s.join(),i]));
 const neg=(i,k)=>(k-i%k)%k;
 const reversed=v=>v<3?neg(v,3):v<3+b?rim(neg(v-3,b)):v<tip?ctr(neg(v-3-b+1,b)):tip;
 const fImage=face.map(s=>iid.get(s.map(reversed).sort((x,y)=>x-y).join()));
 if(fImage.some((j,i)=>j===undefined||fImage[j]!==i))throw Error("not a cellular involution");
 const h=(j,s)=>j*m+s,p=(j,s)=>(3+j)*m+s,disk=6*m;
 const above=Array.from({length:disk+1},()=>[]);
 for(let x=0;x<m;x++)for(let y=0;y<m;y++)if(face[x].every(v=>face[y].includes(v))){
    for(let j=0;j<3;j++){
      if(x!==y){above[h(j,x)].push(h(j,y));above[p(j,x)].push(p(j,y));}
      above[h(j,x)].push(p(j,y));
      above[h((j+1)%3,j===2?fImage[x]:x)].push(p(j,y));
    }
 }
 for(let j=0;j<3;j++){above[h(j,tid)].push(disk);above[p(j,tid)].push(disk);}
 for(const row of above){row.sort((a,b)=>a-b);if(row.length!==new Set(row).size)throw Error("duplicate comparison");}
 const levels=[[],[],[],[]];
 function walk(t){if(t.length>4)throw Error("wrong dimension");levels[t.length-1].push(t);for(const w of above[t.at(-1)])walk([...t,w]);}
 for(let v=0;v<=disk;v++)walk([v]);
 if(levels[3].some(f=>f.includes(disk)))throw Error("disk should be outside all top facets");
 return {levels,disk,tip,faceCounts:simplices.map(f=>f.size)};
}
const model=reflectionTorus();
if(model.disk!==798 || model.levels[0].some(([v])=>v>798))throw new Error("unexpected full vertex labels");
process.stdout.write(JSON.stringify(model.levels[3]));
