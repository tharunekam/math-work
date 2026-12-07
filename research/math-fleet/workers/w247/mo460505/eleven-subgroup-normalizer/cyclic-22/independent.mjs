import assert from 'node:assert/strict';
import {c22Matrices,layer22Cells,c22Shapes,c22CanonicalA} from './verify.mjs';

function independent22(M,base,P,ord,first) {
  const target=((1<<22)-1)^2049,ones=(1<<22)-1;
  const tileCache=new Map,allow=new Map,memos=new Map;
  const ar=[0,1,2],pairs=[[0,1],[0,2],[1,2]];
  function tile(a,b,p,q){
    const code=((a*5+b)*100+p)*100+q;
    if(tileCache.has(code))return tileCache.get(code);
    const z=base[a][p][0],w=base[b][q][0];
    let m=0,raw=0;for(const x of z)for(const y of w){m|=1<<((y-x+22)%22);raw++;}
    let n=0;for(let t=m;t;t&=t-1)n++;
    if(raw!==n){tileCache.set(code,0);return 0;}
    let k=m;const op=[];
    for(let h=0;h<22;h++){k=Math.min(k,m);if(!(m&2049))op.push(m);m=((m<<1)&ones)|(m>>>21);}
    if(!op.length)k=0;else if(!allow.has(k))allow.set(k,[...new Set(op)]);
    tileCache.set(code,k);return k;
  }
  function pairFits(a,b,I,J){
    const t=[];for(let r=0;r<6;r++)if(M[r][a]&&M[r][b]){
      const k=tile(M[r][a],M[r][b],P[a][I][r],P[b][J][r]);if(!k)return false;t.push(k);
    }
    t.sort((m,n)=>m-n);const key=t.join(',');if(memos.has(key))return memos.get(key);
    let halves=[[],[]],prod=[1,1];for(const x of t){const k=prod[0]<=prod[1]?0:1;halves[k].push(allow.get(x));prod[k]*=allow.get(x).length;}
    const left=new Set;function join(rows,j,m,cb){if(j===rows.length)return cb(m);
      for(let v of rows[j])if(!(v&m)&&join(rows,j+1,m|v,cb))return true;return false;}
    join(halves[0],0,0,m=>{left.add(m);return false;});
    const ok=join(halves[1],0,0,m=>left.has(m^target));memos.set(key,ok);return ok;
  }
  function direct(s){
    const choices=M.map((row,r)=>{
      const cols=ar.filter(c=>row[c]>0),tuples=[],v=[0,0,0];
      function pick(j){
        if(j===cols.length){const t=[0,0,0];
          for(let i=0;i<3;i++){const [a,b]=pairs[i];if(!row[a]||!row[b])continue;
            for(let x of base[row[a]][P[a][s[a]][r]][0])for(let y of base[row[b]][P[b][s[b]][r]][0]){
              const bit=1<<((44+v[b]+y-v[a]-x)%22);if((bit&2049)||(t[i]&bit))return;t[i]|=bit;
            }
          }
          tuples.push(t);return;
        }
        for(let x=0;x<(j===0?1:22);x++){v[cols[j]]=x;pick(j+1);}
      }
      pick(0);return tuples;
    });
    choices.sort((a,b)=>a.length-b.length);let n=0;
    function solve(j,x,y,z){
      n++;if(j===6){if(x!==target||y!==target||z!==target)throw Error('uncovered pair');return true;}
      for(const [a,b,c] of choices[j])if(!((a&x)||(b&y)||(c&z))&&solve(j+1,a|x,b|y,c|z))return true;return false;
    }
    const feasible=solve(0,0,0,0);return{n,feasible};
  }
  const [a,b,c]=ord;let ab=0,ac=0,tries=0,passed=0,nodes=0,physical=0;const bcp=new Map;
  for(const I of first){const B=[],C=[];
    for(let j=0;j<P[b].length;j++)if(pairFits(a,b,I,j))B.push(j);
    for(let j=0;j<P[c].length;j++)if(pairFits(a,c,I,j))C.push(j);
    ab+=B.length;ac+=C.length;for(const J of B)for(const K of C){tries++;const code=J*P[c].length+K;
      if(!bcp.has(code))bcp.set(code,pairFits(b,c,J,K));if(!bcp.get(code))continue;
      const s=[];s[a]=I;s[b]=J;s[c]=K;passed++;const d=direct(s);nodes+=d.n;if(d.feasible)physical++;
    }
  }
  return{ab,ac,tries,passed,nodes,physical};
}

const j=Number(process.argv[2]??0);assert(Number.isInteger(j)&&j>=0&&j<5);
const M=c22Matrices().matrices[j],base=layer22Cells(),P=[0,1,2].map(c=>c22Shapes(M.map(r=>r[c]),base));
const o=[0,1,2].sort((a,b)=>P[a].length-P[b].length);
const first=c22CanonicalA(M.map(r=>r[o[0]]),base,P[o[0]]);
console.log(JSON.stringify({j,...independent22(M,base,P,o,first)}));
