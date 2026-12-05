export function fullHostMomentBasis() {
 const N=2187,n=7,pow=[1,3,9,27,81,243,729],coordinates=Array.from({length:N},(_,x)=>pow.map(p=>Math.floor(x/p)%3)),encode=x=>x.reduce((v,t,i)=>v+t*pow[i],0);
 const neg=x=>encode(coordinates[x].map(t=>(3-t)%3)),rep=x=>Math.min(x,neg(x)),pg=Array.from({length:N},(_,i)=>i).filter(x=>x&&rep(x)===x),index=new Map(pg.map((x,i)=>[x,i]));
 const bits=pg.map((_,i)=>1n<<BigInt(i)),echelon=pg.map(()=>null),hosts=[],rows=[];
 function append(A,B){for(let i=0;i<pg.length;i++){const one=A&bits[i],two=B&bits[i];if(!one&&!two)continue;
   const r=echelon[i];if(!r){echelon[i]=one?[A,B]:[B,A];return true;}
   const c=one?r[1]:r[0],d=one?r[0]:r[1],x=~(A|B),y=~(c|d);
   [A,B]=[(x&c)|(A&y)|(B&d),(x&d)|(B&y)|(A&c)];
 }return false;}
 function host(M){let mask=0n;const P=new Set;
   for(let i=1;i<27;i++){const y=coordinates[i],p=rep(encode(pow.map((_,j)=>(y[0]*M[0][j]+y[1]*M[1][j]+y[2]*M[2][j])%3)));if(!p)throw Error('bad GL basis');P.add(p);mask|=bits[index.get(p)];}
   if(P.size!==13)throw Error('bad projective host');if(append(mask,0n)){hosts.push(M);rows.push([...P]);}
 }
 host([coordinates[1],coordinates[3],coordinates[9]]);
 for(let i=0;i<hosts.length;i++){const M=hosts[i];host(M.map(r=>[...r.slice(1),r[0]]));host(M.map(r=>r.map((v,k)=>k===0?(2*r[1]+v)%3:v)));}
 const exponents=coordinates.filter(v=>[0,6,8,10,12].includes(v.reduce((a,b)=>a+b,0)));
 if(exponents.length!==904||hosts.length!==904)throw Error('full moment-system rank check failed');
 return {point_multiplicity_rank:hosts.length,points:pg.length,exponents,host_bases:hosts.map(A=>A.map(encode)),host_axes:rows};
}

export function independentlyCheckFullMoments(bases) {
 const N=2187,pow=[1,3,9,27,81,243,729],tr=Array.from({length:N},(_,x)=>pow.map(p=>Math.floor(x/p)%3)),encode=q=>q.reduce((n,x,j)=>n+pow[j]*x,0),neg=x=>encode(tr[x].map(q=>(3-q)%3));
 const exp=tr.filter(v=>[0,6,8,10,12].includes(v.reduce((a,b)=>a+b,0))),evaluations=new Map;
 const degreeProfile={};for(const a of exp){const k=a.reduce((x,y)=>x+y,0);degreeProfile[k]=(degreeProfile[k]||0)+1;}
 function values(x){if(!evaluations.has(x))evaluations.set(x,Uint8Array.from(exp,a=>a.reduce((s,v,j)=>s*(v===0?1:v===1?tr[x][j]:tr[x][j]**2)%3,1)));return evaluations.get(x);}
 const matrix=bases.map(B=>{
   const H=B.map(p=>tr[p]),points=new Set;
   for(let t=1;t<27;t++){const z=encode(pow.map((_,i)=>tr[t].slice(0,3).reduce((s,k,j)=>s+k*H[j][i],0)%3));if(!z)throw Error('rank-deficient test space');points.add(Math.min(z,neg(z)));}
   if(points.size!==13)throw Error('invalid model');
   const row=new Uint8Array(exp.length);for(const p of points){const a=values(p);for(let j=0;j<row.length;j++)row[j]+=a[j];}for(let j=0;j<row.length;j++)row[j]%=3;return row;
 });
 const n=matrix.length;if(n!==904||exp.length!==n)throw Error('wrong witness shape');
 const plus1=Uint8Array.from({length:9},(_,k)=>(Math.floor(k/3)+2*(k%3))%3),plus2=Uint8Array.from({length:9},(_,k)=>(Math.floor(k/3)+k%3)%3);
 let determinant=1,swaps=0;
 for(let j=0;j<n;j++){
   let r=j;while(r<n&&!matrix[r][j])r++;if(r===n)throw Error('singular claimed 904 minor at '+j);
   if(r!==j){[matrix[j],matrix[r]]=[matrix[r],matrix[j]];determinant=3-determinant;swaps++;}
   const v=matrix[j],pivot=v[j];determinant=determinant*pivot%3;
   if(pivot===2)for(let k=j;k<n;k++)v[k]=v[k]*2%3;
   for(let i=j+1;i<n;i++){const row=matrix[i],a=row[j];if(!a)continue;const table=a===1?plus1:plus2;for(let k=j;k<n;k++)row[k]=table[row[k]*3+v[k]];}
 }
 return {projective_host_placements:n,selected_coordinates:n,degree_profile:degreeProfile,mod_3_determinant:determinant,elimination_row_swaps:swaps};
}

// Compute the residue needed from the still unselected hosts. The constant
// coordinate of the eventual selected sum is 1; all other coordinates are 0.
export function remainingHostMomentResidue(chosenProjectiveHosts) {
 const powers=[1,3,9,27,81,243,729],trits=x=>powers.map(p=>Math.floor(x/p)%3);
 const exponents=Array.from({length:2187},(_,i)=>trits(i)).filter(a=>[0,6,8,10,12].includes(a.reduce((s,k)=>s+k,0)));
 const residue=new Uint8Array(exponents.length);residue[0]=1;
 for(const points of chosenProjectiveHosts){
   if(points.length!==13||new Set(points).size!==13||points.some(v=>!Number.isInteger(v)||v<1||v>2186))throw Error('expected thirteen distinct nonzero projective axes per host');
   for(const p of points){const x=trits(p);for(let j=0;j<exponents.length;j++){const a=exponents[j],v=a.reduce((s,k,i)=>s*(k===0?1:k===1?x[i]:x[i]*x[i])%3,1);residue[j]=(residue[j]+3-v)%3;}}
 }
 return residue;
}

import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const frozen=JSON.parse(readFileSync(process.argv[2],'utf8'));
 const found=fullHostMomentBasis();
 if(JSON.stringify(found.host_bases)!==JSON.stringify(frozen.selected_host_bases))throw Error('wrong independent host basis');
 const checked=independentlyCheckFullMoments(frozen.selected_host_bases);
 if(JSON.stringify(checked)!==JSON.stringify(frozen.independent_receipt))throw Error('minor differs');
 console.log(JSON.stringify(checked));
}
