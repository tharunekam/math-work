'use strict';
function restoreWeights(z,e,L0,H0,targets,limit){
  const g=z.g,faces=g.faces,roots=175-z.q;let nodes=0,colourNodes=0,limited=false,answer=null;const answers=[];
  const ones=new Int8Array(78),par=new Int8Array(78),flip=new Int8Array(78),cs=new Int8Array(78),ds=new Int8Array(78),val=new Int8Array(78),min=new Int8Array(13),max=new Int8Array(13);
  function find(i){let y=i,p=0;while(par[y]!==y){p^=flip[y];y=par[y];}return y*2+p;}
  function join(a,b){const x=find(a),y=find(b),r=x>>1,s=y>>1;if(r===s)return (x^y)&1;
    par[r]=s;flip[r]=1^(x&1)^(y&1);return true;}
  function search(L,H){if(++nodes>limit){limited=true;return true;}
    let change=true;while(change){change=false;min.fill(0);max.fill(0);
      for(let k=0;k<78;k++){const [a,b]=g.pairs[k];min[a]+=L[k];min[b]+=L[k];max[a]+=H[k];max[b]+=H[k];}
      for(let i=0;i<13;i++)if(max[i]<targets[i]||min[i]>targets[i])return false;
      for(let k=0;k<78;k++){const[a,b]=g.pairs[k],x=Math.max(L[k],H[k]+targets[a]-max[a],H[k]+targets[b]-max[b]),y=Math.min(H[k],L[k]+targets[a]-min[a],L[k]+targets[b]-min[b]);if(x>y)return false;if(x>L[k]||y<H[k]){L[k]=x;H[k]=y;change=true;}}
      for(const tr of faces){const slack=4-L[tr[0]]-L[tr[1]]-L[tr[2]];if(slack<0)return false;for(const k of tr)if(H[k]>L[k]+slack){H[k]=L[k]+slack;change=true;}}
    }
    for(let i=0;i<78;i++){par[i]=i;flip[i]=0;}
    for(const t of faces)if(L[t[0]]&&L[t[1]]&&L[t[2]]){for(let s=0;s<3;s++)if(L[t[s]]===2&&!join(t[(s+1)%3],t[(s+2)%3]))return false;}
    let k=-1,score=-1;for(let t=0;t<78;t++)if(L[t]!==H[t]){const [a,b]=g.pairs[t];const s=4*g.codeg[a][b]+Math.abs((max[a]-targets[a])-(targets[a]-min[a]))+Math.abs((max[b]-targets[b])-(targets[b]-min[b]));if(s>score){score=s;k=t;}}
    const clauses=[];for(const tr of faces)if(tr.every(i=>L[i]===1&&H[i]===1)){
      const f=tr.map(find);if(f.every(j=>j===f[0]))return false;
      if(f.some((a,i)=>f.some((b,j)=>i!==j&&(a^b)===1)))continue;
      clauses.push(f);
    }
    if(k>=0){for(let v=H[k];v>=L[k];v--){const u=L.slice(),w=H.slice();u[k]=w[k]=v;if(search(u,w))return true;}return false;}
    const colors=new Set;cs.fill(0);ds.fill(0);let doubles=0;val.fill(-1);
    for(let i=0;i<78;i++)if(L[i]===2)doubles++;else if(L[i]===1){const f=find(i),r=f>>1;colors.add(r);if(f&1)cs[r]++;else ds[r]++;}
    const labels=[...colors];if(labels.length)val[labels[0]]=0;
    function paint(){colourNodes++;const changed=[];let work=true;
      function fail(){for(const r of changed)val[r]=-1;return false;}
      while(work){work=false;for(const clause of clauses){let seen=0,empty=-1,ambig=false;for(const u of clause){const r=u>>1,v=val[r];if(v<0){if(empty>=0&&empty!==u)ambig=true;empty=u;}else seen|=1<<(v^(u&1));}
        if(seen===3)continue;if(empty<0)return fail();if(!ambig&&seen){const r=empty>>1;val[r]=(seen===1?1:0)^(empty&1);changed.push(r);work=true;}}}
      let lo=doubles,hi=doubles;for(const r of labels){if(val[r]===0)lo+=cs[r],hi+=cs[r];else if(val[r]===1)lo+=ds[r],hi+=ds[r];else{lo+=Math.min(cs[r],ds[r]);hi+=Math.max(cs[r],ds[r]);}}
      if(lo>43+roots||hi<43)return fail();const r=labels.find(r=>val[r]<0);if(r===undefined){answer=Array.from(L,(u,i)=>u===2?3:u===0?0:1<<((find(i)&1)^val[find(i)>>1]));answers.push(answer);return fail();}
      for(let d=0;d<=1;d++){val[r]=d;if(paint())return true;}val[r]=-1;return fail();
    }return paint();
  }
  search(L0.slice(),H0.slice());return {nodes,colourNodes,limited,answers};
}
module.exports={restoreWeights};
