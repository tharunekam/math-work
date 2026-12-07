function finishClasses(sets){
 function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b){const c=a%b;a=b;b=c;}return a;}
 function frac(a,b=1n){if(b===0n)throw Error("division by zero");if(b<0n){a=-a;b=-b;}
 const g=gcd(a,b);return [a/g,b/g];}
 const mul=(a,b)=>frac(a[0]*b[0],a[1]*b[1]);
 const div=(a,b)=>frac(a[0]*b[1],a[1]*b[0]);
 const add=(a,b)=>frac(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
 const sub=(a,b)=>frac(a[0]*b[1]-b[0]*a[1],a[1]*b[1]);
 const cube=a=>[a[0]**3n,a[1]**3n];
 const key=a=>a.join("/");
 function root(n){if(n<0n)return null;if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/3));for(;;){const y=(2n*x+n/(x*x))/3n;if(y>=x)return x*x*x===n?x:null;x=y;}}
 function rationalRoot(v){const x=root(v[0]),y=root(v[1]);return x===null||y===null?null:[x,y];}
 const normalized=sets.map(gr=>{
   const rows=gr.map(t=>t.map(BigInt));
   const a=rows.map(([x,y,d])=>{const m=rationalRoot(frac(rows[0][2],d));if(!m)throw Error("noncube");
     return [mul(frac(x),m),mul(frac(y),m)];});
   return a.sort((l,r)=>Number((l[0][0]*r[0][1]>r[0][0]*l[0][1])?1:-1));
 });
 const lookup=new Map();
 for(const pairs of normalized)for(const [a,b] of pairs){
  const k=key(div(b,a));if(lookup.has(k))throw Error("duplicate primitive ratio");
  lookup.set(k,{pairs,low:a});
 }
 let strips=0, perpendicular=0, candidates=0;
 const witnesses=[];
 for(const pairs of normalized)for(let i=0;i<pairs.length;i++)for(let j=i+1;j<pairs.length;j++)for(let k=j+1;k<pairs.length;k++){
   const rows=[pairs[i],pairs[j],pairs[k]], used=rows.flat().map(key);
   if(new Set(used).size<6)continue;
   strips++;
   // Try every row pair. The other row pair in an actual full grid is another triple-gap class.
   for(const [l,h,v] of [[0,1,2],[0,2,1],[1,2,0]]){
    const q=lookup.get(key(div(rows[h][0],rows[l][0])));if(!q)continue;perpendicular++;
    const factor=div(rows[l][0],q.low);
    for(const [a,b] of q.pairs){
      const x=mul(a,factor),y=mul(b,factor);
      if(used.includes(key(x))||used.includes(key(y)))continue;candidates++;
      const z=rationalRoot(add(cube(x),sub(cube(rows[v][0]),cube(rows[l][0]))));
      if(!z||z[0]<=0n)continue;
      const extra=[];extra[l]=x;extra[h]=y;extra[v]=z;
      const grid=rows.map((p,idx)=>[...p,extra[idx]]);
      if(new Set(grid.flat().map(key)).size!==9)continue;
      for(let m=0;m<3;m++)for(let n=0;n<3;n++){
        const got=add(cube(grid[m][n]),cube(grid[0][0]));
        const want=add(cube(grid[m][0]),cube(grid[0][n]));
        if(key(got)!==key(want))throw Error("invalid additive grid");
      }
      witnesses.push(grid.map(r=>r.map(key)));
    }
   }
 }
 return {stripClassCount:sets.length,distinctSixRootStrips:strips,perpendicularMatches:perpendicular,
 forcedNinthCandidates:candidates,fullGrids:witnesses};
}
const fs=require("node:fs");
const classes=JSON.parse(fs.readFileSync(process.argv[2] || "classes.json","utf8")).tripleClasses;
console.log(JSON.stringify(finishClasses(classes),null,2));
