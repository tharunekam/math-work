'use strict';
// Compute each field folding matrix in a true extension basis and test direct B_s sums.
function field(p,n) {
  const q=p**n, mod=x=>((x%p)+p)%p;
  const digits=Array.from({length:q},(_,x)=>Array.from({length:n},(_,j)=>Math.floor(x/p**j)%p));
  const pack=v=>v.reduce((s,a,i)=>s+mod(a)*p**i,0);
  let poly=Array(n).fill(0);
  if(n>1){
    let found=false;
    for(let f=1;f<q&&!found;f++){
      poly=digits[f];
      // For degree two and three a polynomial is irreducible iff it has no base-field root.
      found=Array.from({length:p},(_,x)=>x).every(x=>mod(x**n+poly.reduce((s,a,i)=>s+a*x**i,0))!==0);
      if(found&&n===4){for(let a=0;a<p&&found;a++)for(let b=0;b<p&&found;b++){let v=[...poly,1];for(let i=4;i>=2;i--){v[i-1]-=a*v[i];v[i-2]-=b*v[i]}if(mod(v[0])===0&&mod(v[1])===0)found=false;}}
    }
    if(!found||n>4)throw Error('unimplemented extension');
  }
  const add=Array.from({length:q},()=>Array(q)),mul=Array.from({length:q},()=>Array(q));
  for(let x=0;x<q;x++)for(let y=0;y<q;y++){
    add[x][y]=pack(digits[x].map((v,i)=>v+digits[y][i]));
    const z=Array(2*n-1).fill(0);
    for(let i=0;i<n;i++)for(let j=0;j<n;j++)z[i+j]+=digits[x][i]*digits[y][j];
    for(let d=2*n-2;d>=n;d--)for(let i=0;i<n;i++)z[d-n+i]-=z[d]*poly[i];
    mul[x][y]=pack(z.slice(0,n));
  }
  const pow=(x,d)=>{let a=1;while(d){if(d%2)a=mul[a][x];x=mul[x][x];d=Math.floor(d/2);}return a;};
  const neg=x=>mul[p-1][x];
  return {p,n,q,poly,add,mul,pow,neg};
}

function check(p,d,h){
  const F=field(p,d),{q,add,mul,pow}=F,alpha=p,deg=d*h;
  const digits=x=>Array.from({length:d},(_,i)=>Math.floor(x/p**i)%p);
  let coeff=[1];const T=[0,...Array.from({length:d},(_,i)=>pow(alpha,i))],mat=[];
  for(let j=1;j<=h;j++){
    const next=Array(coeff.length+d).fill(0);
    for(let i=0;i<coeff.length;i++)for(let k=1;k<=d;k++)next[i+k]=add[next[i+k]][mul[coeff[i]][T[k]]];
    coeff=next;
    for(let b=0;b<d;b++)mat.push(Array.from({length:deg},(_,i)=>digits(coeff[i+1]||0)[b]));
  }
  const elim=mat.map(r=>r.slice());let rank=0;const mod=x=>(x%p+p)%p;
  for(let j=0;j<deg;j++){
    let k=rank;while(k<deg&&!elim[k][j])k++;if(k===deg)continue;
    [elim[k],elim[rank]]=[elim[rank],elim[k]];let a=1;while(elim[rank][j]*a%p!==1)a++;
    for(k=rank+1;k<deg;k++){const f=elim[k][j]*a%p;for(let l=j;l<deg;l++)elim[k][l]=mod(elim[k][l]-f*elim[rank][l]);}rank++;
  }
  if((rank===deg)!==(h===1||d===1||h+d<=p+1))throw Error('characteristic prediction failed');
  const points=Array.from({length:p},(_,u)=>{
    let x=0;for(let i=1;i<=d;i++)x=add[x][mul[T[i]][pow(u,i)]];
    const out=Array.from({length:h},(_,j)=>pow(x,j+1)),expected=out.flatMap(digits);
    for(let j=0;j<deg;j++)if(mat[j].reduce((s,c,i)=>mod(s+c*pow(u,i+1)),0)!==expected[j])throw Error('coordinate map mismatch');
    return out;
  });
  const order=Math.min(deg,p-1);let count=null;
  if(rank===deg&&p<=13&&order<=6){
    let seen=new Set(),rows=0;function visit(i,left,sum){if(!left){rows++;seen.add(sum.join(','));return;}for(let u=i;u<p;u++)visit(u,left-1,sum.map((v,j)=>add[v][points[u][j]]));}
    visit(0,order,Array(h).fill(0));if(rows!==seen.size)throw Error('direct collision');count=rows;
  }
  return {p,d,h,q,field_polynomial:F.poly,ambient_scalar_rank:rank,ambient_dimension:deg,checked_higher_order:count===null?null:order,distinct_sorted_sums:count};
}
function run(){return [[5,2,2],[7,2,3],[11,2,3],[7,3,2],[5,2,4],[5,3,4],[5,3,3],[3,2,3],[3,2,2],[7,2,7]].map(x=>check(...x))}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));
