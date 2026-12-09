'use strict';
function partitions(pattern,requireEquilateral=false){
 if(pattern.length!==15||new Set(pattern).size!==4||Math.max(...pattern)!==3)throw Error("expected normalized four-color six-point core");
 const A=Array.from({length:6},()=>Array(6).fill(-1));let h=0;for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)A[i][j]=A[j][i]=pattern[h++];
 const bits=Array.from({length:128},(_,n)=>{let z=0;for(;n;n&=n-1)z++;return z;});
 const sets=Array.from({length:7},()=>[]);for(let m=0;m<64;m++){const p=[];for(let i=0;i<6;i++)if(m>>i&1)p.push(i);let mask=0;for(let i=0;i<p.length;i++)for(let j=0;j<i;j++)mask|=1<<A[p[i]][p[j]];sets[p.length].push({p,m,old:mask});}
 const names=[],buff=Array(6);function generate(d,m){
   if(d===6){if((m&112)!==112)return;const spoke=Array(64).fill(0);for(let t=1;t<64;t++){const b=t&-t;spoke[t]=spoke[t-b]|1<<buff[31-Math.clz32(b)];}
     if(sets[5].some(t=>{const n=bits[t.old|spoke[t.m]];return n===5||n===6;}))return;
     const seen=[];for(const c of buff)if(c>=4&&!seen.includes(c))seen.push(c);
     names.push({spoke,p:buff.join(''),canonical:seen.join('')==='456'});return;}
   for(let c=0;c<7;c++){buff[d]=c;generate(d+1,m|1<<c);}
 }generate(0,0);
 function allowed(base,target){
   const n=bits[base];if(target===7){if(n===7)return 127;if(n===6)return 127^base;return 0;}
   if(n===7||n<=3)return 127;if(n===4)return base;if(n===6)return 127^base;return 0;
 }
 function compatible(x,y){let options=127;for(const k of [5,4])for(const t of sets[k]){
   options&=allowed(t.old|x.spoke[t.m]|y.spoke[t.m],k+2);if(!options)return 0;
 }return options;}
 const pair=names.map((x,i)=>Uint8Array.from(names,(y,j)=>i===j?0:compatible(x,y)));
 let pairs=0,triangles=0,boards=0;const wordExamples=[];for(let i=0;i<names.length;i++)for(let j=0;j<i;j++)if(pair[i][j])pairs++;
 for(let i=0;i<names.length;i++)if(names[i].canonical)for(let j=0;j<names.length;j++)if(pair[i][j])for(let k=0;k<j;k++)if(pair[i][k]&&pair[j][k]){
   triangles++;
   const seeds=[...sets[3],...sets[4]].map(t=>[t.p.length+3,t.old|names[i].spoke[t.m]|names[j].spoke[t.m]|names[k].spoke[t.m]]);
   for(let x=pair[i][j];x;x&=x-1)for(let y=pair[i][k];y;y&=y-1)for(let z=pair[j][k];z;z&=z-1){
     if(requireEquilateral&&((x&-x)!==(y&-y)||(x&-x)!==(z&-z)))continue;
     const fresh=(x&-x)|(y&-y)|(z&-z);
     if(seeds.some(([n,m])=>{const l=bits[m|fresh];return n===7?l!==7:l===5||l===6;}))continue;
     boards++;if(wordExamples.length<3)wordExamples.push([names[i].p,names[j].p,names[k].p,[x&-x,y&-y,z&-z]]);
   }
 }
 return {profiles:names.length,pairs,triangles,boards,wordExamples};
}
module.exports={partitions};
if(require.main===module){const fs=require('node:fs'),P=JSON.parse(fs.readFileSync(process.argv[2],'utf8')).patterns;const rows=[];for(let i=0;i<P.length;i++)if(new Set(P[i]).size===4)rows.push({i,...partitions(P[i])});console.log(JSON.stringify({rows,regularTriple:partitions(P[15839],true)}));}
