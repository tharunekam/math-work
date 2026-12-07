function verifyPacked(catalogue,certs){
 const {levels}=catalogue,{outputs,leaves}=certs;const bits=(m,i)=>(m>>>i)&1;
 const perms=[];function permutations(u,v,odd){if(!u.length){perms.push([v,odd?-1:1]);return;}for(let i=0;i<u.length;i++)permutations(u.filter(x=>x!==u[i]),v.concat(u[i]),odd^(i%2));}permutations([0,1,2,3,4],[],0);
 const names=['minor','fourClique','twoCentres','frozenTriangle','frozenRectangle','relabel'];const stats=Object.fromEntries(names.map(x=>[x,0]));let bad=[];
 const digits=(t,n,base)=>Array.from({length:n},()=>{let v=t%base;t=Math.floor(t/base);return v;});
 const pick=(mask,n)=>Array.from({length:n},(_,i)=>i).filter(i=>bits(mask,i));
 function verify(rs,packed){const n=rs.length,tag=packed%8,pay=Math.floor(packed/8),e=(i,j)=>bits(rs[i],j);stats[names[tag]]++;
 const left=pick(pay%1024,n),right=pick(Math.floor(pay/1024),n);const pairs=xs=>xs.flatMap((x,i)=>xs.slice(i+1).map(y=>[x,y]));const all=(xs,fun)=>xs.every(([x,y])=>fun(x,y));const cross=(xs,ys,fun)=>xs.every(x=>ys.every(y=>fun(x,y)));
 if(tag===0){if(left.length!==5||right.length!==5)return false;const table=left.map(i=>right.map(j=>e(i,0)+e(j,0)-e(i,j)));let sum=0;for(const [p,s] of perms){let prod=s;for(let i=0;i<5;i++)prod*=table[i][p[i]];sum+=prod;}return sum%3!==0;}
 if(tag===1)return left.length===4&&all(pairs(left),e);
 if(tag===2)return left.length===2&&right.length===3&&!left.some(x=>right.includes(x))&&all(pairs(right),(x,y)=>!e(x,y))&&cross(left,right,e);
 if(tag===3)return left.length===2&&right.length===3&&!left.some(x=>right.includes(x))&&!e(left[0],left[1])&&all(pairs(right),e)&&cross(left,right,(x,y)=>!e(x,y));
 if(tag===4){const [i,j,a,b,c,d]=digits(pay,6,10);const scope=[a,b,c,d];return i!==j&&[i,j,...scope].every(x=>x<n)&&!e(i,j)&&!scope.includes(i)&&!scope.includes(j)&&cross([i,j],scope,(x,y)=>!e(x,y))&&e(a,b)&&e(c,d)&&!(e(a,c)&&e(b,d))&&!(e(a,d)&&e(b,c));}
 if(tag===5){const dest=levels[n][pay%64];let k=Math.floor(pay/64);if(!dest)return false;const d=[];for(let i=0;i<n;i++){d.unshift(k%(i+1));k=Math.floor(k/(i+1));}if(k)return false;const unused=rs.map((_,i)=>i),pr=d.map(j=>unused.splice(j,1)[0]);return rs.every((_,i)=>rs.every((_,j)=>e(pr[i],pr[j])===bits(dest[i],j)));}
 return false;}
 const check=(r,c)=>{if(!verify(r,c)&&bad.length<8)bad.push([r,c]);};
 for(let t=0;t<2;t++){const n=t?6:5,mandatory=t?[[0,1],[2,3],[4,5]]:[[0,1],[1,2],[3,4]],a=[];for(let j=0;j<n;j++)for(let i=0;i<j;i++)if(!mandatory.some(p=>p[0]===i&&p[1]===j))a.push([i,j]);const words=outputs[t?'seedMatching':'seedPath'][0];if(words.length!==2**a.length)throw Error('bad seeds');for(let k=0;k<words.length;k++){const r=Array(n).fill(0);for(const [i,j] of mandatory.concat(a.filter((_,i)=>bits(k,i)))){r[i]+=2**j;r[j]+=2**i;}check(r,words[k]);}}
 for(let n=5;n<10;n++){const words=outputs['n'+n];if(words.length!==levels[n].length)throw Error('row number mismatch');for(let b=0;b<words.length;b++){if(words[b].length!==2**n)throw Error('bad extension size');const r=levels[n][b];for(let k=0;k<2**n;k++){const vals=r.map((v,j)=>v+bits(k,j)*2**n);vals.push(k);check(vals,words[b][k]);}}}
 if(leaves.length!==levels[10].length)throw Error('bad leaves');for(let i=0;i<leaves.length;i++){const [v,a,b,c]=digits(leaves[i],4,10);if(new Set([v,a,b,c]).size!==4||![a,b,c].every(j=>levels[10][i][j]===2**v))bad.push([i,leaves[i]]);}
 if(bad.length)throw Error(JSON.stringify(bad));return {status:'passed',...stats,terminal_pendant_triples:leaves.length,minor_evaluator:'exact independent 120-permutation integer determinant modulo 3'};}
import fs from 'node:fs';
const src = new URL('./',import.meta.url);
function read(name) {return JSON.parse(fs.readFileSync(new URL(name,src),'utf8'));}
const catalogue=read('../direct-ten-graph-catalogue.json');
const outputs=Object.fromEntries(['seedPath','seedMatching','n5','n6','n7','n8','n9'].map(k=>[k,read(k+'.json')]));
console.log(JSON.stringify(verifyPacked(catalogue,{outputs,leaves:read('leaves.json')}),null,2));
