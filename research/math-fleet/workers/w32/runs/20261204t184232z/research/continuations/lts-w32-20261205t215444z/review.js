const review = function review(data,reported){
 const gcd=(a,b)=>{while(b!==0n){let z=a%b;a=b;b=z}return a<0n?-a:a};
 const mod=(a,p)=>(a%p+p)%p;
 let pairs=0,fields=0,collisions=0,checkedCoordinates=0;
 for(const set of data){const ps=set.blocks.flat().map(BigInt);const roots=ps.map(p=>{for(let x=1n;x<p;x++)if((x*x+1n)%p===0n)return x;throw Error("no split")});const omegas=ps.map((p,k)=>{if(k<5)return 0n;for(let x=2n;x<p;x++)if((x*x+x+1n)%p===0n)return x;throw Error("no cube root")});
 const points=set.nearest512.map(row=>{const [x,y]=row.xy.map(BigInt);for(let k=0;k<10;k++){const expected=k<5?BigInt(row.tag[k]):omegas[k]**BigInt(row.tag[k]);if(mod(x+roots[k]*y-expected,ps[k])!==0n)throw Error("membership");checkedCoordinates++}return {x,y,tag:row.tag}});
 if(new Set(points.map(p=>p.x+","+p.y)).size!==points.length)throw Error("not distinct");
 for(const n of [16,32,64,128,256])for(const partition of ["alternating","radial"]){const a=[],b=[];for(let i=0;i<2*n;i++){if(partition==="alternating"?i%2===0:i<n)a.push(points[i]);else b.push(points[i]);}
 const palette=new Map();let g=0n,max=0n;
 for(const u of a)for(const v of b){pairs++;const dx=u.x-v.x,dy=u.y-v.y;const t=(dx+dy)**2n-2n*dx*dy;let mask=0,div=1n;for(let k=0;k<10;k++)if(u.tag[k]===v.tag[k]){mask|=1<<k;div*=ps[k]}if(t<=0n||t%div!==0n||!(mask&31)||!(mask&992))throw Error("pair");
 g=gcd(g,t);if(t>max)max=t;
 // Encode antipodal classes by the Gaussian square, independently of sign convention.
 const square=(dx*dx-dy*dy)+","+(2n*dx*dy);let m=palette.get(t);if(!m){m=new Map();palette.set(t,m)}if(m.has(square)&&m.get(square)!==mask)throw Error("support");m.set(square,mask);}
 let count=0,groups=0;for(const m of palette.values()){count+=m.size*(m.size-1)/2;groups+=new Set(m.values()).size}collisions+=count;
 const expected=reported.cases.find(c=>JSON.stringify(c.primeBlocks)===JSON.stringify(set.blocks)&&c.n===n&&c.partition===partition);const actual={actualPalette:palette.size,primitive:g===1n,maxSquaredNorm:String(max),groups,collisions:count};for(const [k,v] of Object.entries(actual)){if(expected[k]!==v)throw Error("field "+k);fields++;}
 }}
 return {pairs,fields,collisions,checkedCoordinates,agreement:true};
};
const fs = require('fs');
const data=[1,2,3].map(j=>JSON.parse(fs.readFileSync('coordinates-'+j+'.json','utf8')));
console.log(JSON.stringify(review(data,JSON.parse(fs.readFileSync('summary.json','utf8'))),null,2));
