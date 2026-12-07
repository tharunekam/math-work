function makeBlock(){
 const mod=x=>((x%3)+3)%3;
 function det(A,i,j,k){return mod(A[0][i]*(A[1][j]*A[2][k]-A[1][k]*A[2][j])-A[0][j]*(A[1][i]*A[2][k]-A[1][k]*A[2][i])+A[0][k]*(A[1][i]*A[2][j]-A[1][j]*A[2][i]))}
 const nums=[0,1,2,3,4,5],parts=[];for(let j=1;j<6;j++)for(let k=j+1;k<6;k++){let I=[0,j,k],other=nums.filter(v=>!I.includes(v));parts.push([I,other])}
 const basis=[];function eliminate(row){let v=row.slice();for(let i=0;i<10;i++)if(v[i]){if(!basis[i]){let f=v[i];basis[i]=v.map(x=>mod(x*f));return;}let q=v[i];for(let j=i;j<10;j++)v[j]=mod(v[j]-q*basis[i][j])}}
 let spaces=0;for(let a=0;a<6;a++)for(let b=a+1;b<6;b++)for(let c=b+1;c<6;c++){let piv=[a,b,c],free=[];for(let i=0;i<3;i++)for(let j=piv[i]+1;j<6;j++)if(!piv.includes(j))free.push([i,j]);for(let z=0;z<3**free.length;z++){const A=Array.from({length:3},()=>Array(6).fill(0));for(let i=0;i<3;i++)A[i][piv[i]]=1;let t=z;for(let [i,j]of free){A[i][j]=t%3;t=Math.floor(t/3)}eliminate(parts.map(([I,J])=>det(A,...I)*det(A,...J)%3));spaces++;}}
 const B=basis.filter(Boolean),dot=(a,b)=>mod(a.reduce((s,x,i)=>s+x*b[i],0)),G=B.map(a=>B.map(b=>dot(a,b))),valid=[];for(let i=0;i<3**B.length;i++){let v=Array(10).fill(0),q=i;for(let row of B){let coeff=q%3;q=Math.floor(q/3);for(let j=0;j<10;j++)v[j]=mod(v[j]+coeff*row[j])}if(B.every(b=>dot(v,b)===0))valid.push(v)}
 return {ternary_vector_three_planes:spaces,complementary_minors:parts,span_rank:B.length,basis:B,gram:G,radical_word_count:valid.length,radical_dimension:Math.round(Math.log(valid.length)/Math.log(3)),radical_vectors:valid};}

function independentBlock(){
const id=x=>x.slice().sort((a,b)=>a-b).join(''),all=[0,1,2,3,4,5],norm=x=>(x%3+3)%3;
const triples=[];for(let a=1;a<6;a++)for(let b=a+1;b<6;b++)triples.push([0,a,b]);const slots=new Map;triples.forEach((s,i)=>{slots.set(id(s),i);slots.set(id(all.filter(n=>!s.includes(n))),i)});
function parity(xs){let n=0;for(let i=0;i<xs.length;i++)for(let j=0;j<i;j++)if(xs[j]>xs[i])n++;return n%2?-1:1}
function echelon(matrix){const v=matrix.map(q=>q.slice());let rank=0;for(let j=0;j<(v[0]?.length||0)&&rank<v.length;j++){let best=rank;while(best<v.length&&!v[best][j])best++;if(best===v.length)continue;[v[rank],v[best]]=[v[best],v[rank]];let c=v[rank][j];v[rank]=v[rank].map(x=>norm(x*c));for(let i=0;i<v.length;i++)if(i!==rank&&v[i][j]){let a=v[i][j];v[i]=v[i].map((x,k)=>norm(x-a*v[rank][k]))}rank++;}return v.slice(0,rank);}
const P=[];for(let a=0;a<6;a++)for(let b=a+1;b<6;b++){let j=all.filter(x=>x!==a&&x!==b);let r=Array(10).fill(0);for(let i=0;i<4;i++){let k=[a,b,j[i]];r[slots.get(id(k))]=norm((i%2?-1:1)*parity(k));}P.push(r)}
function match(nums){if(!nums.length)return [[]];let first=nums[0],out=[];for(let i=1;i<nums.length;i++){let b=nums[i];for(let t of match(nums.filter(x=>x!==first&&x!==b)))out.push([[first,b],...t])}return out}
const M=[];for(let pairs of match(all)){function minor(t){let find=t.map(x=>pairs.findIndex(a=>a.includes(x)));return new Set(find).size===3?parity(find):0}M.push(triples.map(t=>norm(minor(t)*minor(all.filter(x=>!t.includes(x))))))}
const P0=echelon(P),M0=echelon(M),G=M0.map(v=>M0.map(w=>norm(v.reduce((n,x,i)=>n+x*w[i],0))));if(P0.length!==5||M0.length!==5||M0.some(v=>P0.some(w=>norm(v.reduce((n,x,i)=>n+x*w[i],0)))))throw Error('projected Plucker span failed');const g=echelon(G).length;if(g!==1)throw Error('wrong radical');return {universal_relations:15,rank_relations:P0.length,matching_planes:15,rank_products:M0.length,pairing_rank:g,radical_dimension:5-g,relation_rref:P0,product_rref:M0,dot:G};}

console.log(JSON.stringify({independent:independentBlock(), exhaustive:makeBlock()}));
