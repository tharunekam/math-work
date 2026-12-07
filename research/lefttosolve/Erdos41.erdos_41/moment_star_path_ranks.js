'use strict';
// Enumerate the spans of every subset of role vectors on the directed packet path.
function runCase(p,ell,t){
  const m=t-1,mod=z=>(z%p+p)%p,inv=Array(p).fill(0);inv[1]=1;
  for(let i=2;i<p;i++)inv[i]=p-Math.floor(p/i)*inv[p%i]%p;
  const pow=(a,n)=>{let r=1;for(let i=0;i<n;i++)r=r*a%p;return r;};
  const roots=Array.from({length:p-1},(_,i)=>i+1).filter(x=>pow(x,ell)===1);
  if(roots.length!==ell)throw Error('wrong subgroup');
  const forms=[];
  for(let i=1;i<=t;i++)for(const z of roots){
    if(i===t&&z===1)continue;const v=Array(m).fill(0);
    if(i>1)v[i-2]=mod(1-z);if(i<t)v[i-1]=z;
    forms.push(v);
  }
  function extend(basis,v){
    const u=[...v];for(const r of basis){const j=r.findIndex(x=>x!==0),c=u[j];for(let i=0;i<m;i++)u[i]=mod(u[i]-c*r[i]);}
    const j=u.findIndex(x=>x!==0);if(j<0)return basis;
    const c=inv[u[j]];for(let i=0;i<m;i++)u[i]=u[i]*c%p;
    const next=basis.map(r=>r.map((x,i)=>mod(x-r[j]*u[i])));next.push(u);
    next.sort((a,b)=>a.findIndex(x=>x!==0)-b.findIndex(x=>x!==0));return next;
  }
  const key=b=>JSON.stringify(b);const spans=new Map([[key([]),[]]]);
  for(const f of forms)for(const b of [...spans.values()]){const a=extend(b,f);spans.set(key(a),a);}
  const max=Array(m+1).fill(0),counts=Array(m+1).fill(0);
  for(const b of spans.values()){
    const hits=forms.filter(v=>extend(b,v)===b).length;
    max[b.length]=Math.max(max[b.length],hits);counts[b.length]++;
    if(b.length<m&&hits>ell*b.length)throw Error('rank-density violation');
  }
  if(max[m]!==t*ell-1)throw Error('wrong full-rank count');
  return {p,ell,t,dimension:m,carrier_matroid_subspaces_by_rank:counts,maximum_contained_roles_by_rank:max};
}
function run(){return [[7,3],[17,4],[11,5],[13,6]].flatMap(([p,l])=>[2,3,4,5].map(t=>runCase(p,l,t)))}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));
