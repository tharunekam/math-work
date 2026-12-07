import fs from 'node:fs';
function checkSigned(input){
 const catalogue=input.certificates,embedded=input.embeddings,passed=[];const slot=(n,i,j)=>{const a=Math.min(i,j),b=Math.max(i,j);return a*(2*n-a-1)/2+b-a-1;};for(const rec of catalogue){
 const {w,terms,factors,factor}=rec.certificate,n=w.length===15?6:7;
 const hue=(i,j)=>+w[slot(n,i,j)];const dict=new Map();
 function coefficient(vars,z){const key=vars.slice().sort((a,b)=>a-b).join('');dict.set(key,(dict.get(key)||0n)+BigInt(z));}
 function detEntry(i,j){return [[hue(0,i),1],[hue(0,j),1],...(i===j?[]:[[hue(i,j),-1]])];}
 for(const [scale,rows,cols]of terms){for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++)if(a!==b&&a!==c&&b!==c){
 const sign=(((a>b)+(a>c)+(b>c))%2===0)?1:-1;
 for(const [u,x]of detEntry(rows[0],cols[a]))for(const [v,y]of detEntry(rows[1],cols[b]))for(const [t,z]of detEntry(rows[2],cols[c]))coefficient([u,v,t],scale*sign*x*y*z);
 }}
 function expand(i,m,z){if(i===factors.length){coefficient(m,z);return;}const [a,b]=factors[i];expand(i+1,[...m,a],z);if(b>=0)expand(i+1,[...m,b],-z);}
 expand(0,[],-factor);if([...dict.values()].some(c=>c!==0n))throw Error('nonzero polynomial residual on '+w);
 passed.push({sites:n,terms:terms.length,differentMonomialsEncountered:dict.size});
 }
 let equations=0;for(const r of embedded){const c=catalogue[r.obstruction].certificate,n=r.sites.length;if(new Set(r.sites).size!==n||new Set(r.hues).size!==5)throw Error('non-injective embedded maps');for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){equations++;if(r.hues[+c.w[slot(n,i,j)]]!==+r.word[slot(9,r.sites[i],r.sites[j])])throw Error('invalid induced obstruction embedding');}}
 return {degree:3,arithmetic:'Signed integer coefficients, exact zeros in each monomial',obstructions:passed,siteHueEdgeEquations:equations};
}
console.log(JSON.stringify(checkSigned(JSON.parse(fs.readFileSync(process.argv[2],"utf8"))),null,2));
