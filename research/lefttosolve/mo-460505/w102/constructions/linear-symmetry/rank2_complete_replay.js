function verify(b,d) {
  const N=2187;
  const D=Array.from({length:N},(_,x)=>Array.from({length:7},(_,j)=>Math.floor(x/3**j)%3));
  const enc=a=>a.reduce((s,v,i)=>s+v*3**i,0);
  const neg=D.map(a=>enc(a.map(x=>(3-x)%3)));
  const norm=D.map((a,i)=>a.find(x=>x!==0)===2?neg[i]:i);
  const add=Array.from({length:N},(_,i)=>{const a=new Uint16Array(N);for(let j=0;j<N;j++){let s=0,p=1;for(let k=0;k<7;k++,p*=3)s+=p*((D[i][k]+D[j][k])%3);a[j]=s;}return a;});
  const fadd=(x,y)=>((x%3+y%3)%3)+3*((Math.floor(x/3)+Math.floor(y/3))%3);
  const mul=(x,y)=>((9+x%3*(y%3)-Math.floor(x/3)*Math.floor(y/3))%3)+3*((x%3*Math.floor(y/3)+y%3*Math.floor(x/3))%3);
  const cube=x=>mul(mul(x,x),x), inv=x=>{for(let y=1;y<9;y++)if(mul(x,y)===1)return y;throw Error("zero inverse");};
  const act=(x,a)=>{const u=x%9,v=Math.floor(x/9)%3,k=Math.floor(x/27)%9,t=Math.floor(x/243);
    return norm[fadd(u,fadd(mul(a,k),fadd(mul(2,mul(mul(a,a),t)),mul(b,mul(cube(a),t)))))+9*((v+2*(mul(d,mul(cube(a),t))%3))%3)+27*fadd(k,mul(a,t))+243*t];};
  const hs=Array.from({length:26},(_,i)=>i+1).filter(i=>norm[i]===i), hi=new Int8Array(27).fill(-1);hs.forEach((x,i)=>hi[x]=i);
  const pop32=x=>{x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0F0F0F0F)*0x01010101)>>>24;};
  const pop=x=>pop32(Number(x&0xffffffffn))+pop32(Number((x>>32n)&0xffffffffn))+pop32(Number((x>>64n)&0xffffffffn))+pop32(Number(x>>96n));
  const low=x=>{let k=0;while((x&0xffffffffn)===0n){x>>=32n;k+=32;}const y=Number(x&0xffffffffn);return k+31-Math.clz32(y&-y);};
  const bit=Array.from({length:108},(_,i)=>1n<<BigInt(i)), full=(1n<<108n)-1n;
  const qds=[];for(let m=0;m<8192;m++)if(pop32(m)===4){let ok=true;for(let i=0;i<13;i++)if(m>>i&1)for(let j=i+1;j<13;j++)if(m>>j&1){if((m>>hi[norm[add[hs[i]][hs[j]]]]&1)||(m>>hi[norm[add[hs[i]][neg[hs[j]]]]]&1))ok=false;}if(ok)qds.push(m);}
  if(qds.length!==234)throw Error("quadrangle count");
  const label=new Int16Array(N).fill(-1),reps=[],points=[],ts=[1,3,4,7];
  for(let i=0;i<108;i++){let x=Math.floor(i%27/3)+9*(i%3)+243*ts[Math.floor(i/27)];reps.push(x);for(let a=0;a<9;a++){let y=act(x,a);if(label[y]!==-1)throw Error("orbit overlap");label[y]=i;points.push(y);}}
  // Independent orbit restriction construction: unordered physical pairs, both secants.
  let pair=bit.map((z,i)=>full^z), tr=Array.from({length:108},()=>Array(108).fill(full)), ban=Array.from({length:108},()=>new Uint16Array(108)), good=Array(108).fill(true);
  for(let i=0;i<points.length;i++)for(let j=i+1;j<points.length;j++){const x=points[i],y=points[j],a=label[x],c=label[y];for(const z of [norm[add[x][y]],norm[add[x][neg[y]]]]){const e=label[z];if(e<0){if(z>0&&z<27){ban[a][c]|=1<<hi[z];ban[c][a]|=1<<hi[z];}continue;}if(a===c&&c===e)good[a]=false;else if(a===c||a===e||c===e){const p=a===c?e:a===e?c:a,q=a===c?a:a===e?a:c;pair[p]&=~bit[q];pair[q]&=~bit[p];}else{tr[a][c]&=~bit[e];tr[c][a]&=~bit[e];tr[a][e]&=~bit[c];tr[e][a]&=~bit[c];tr[c][e]&=~bit[a];tr[e][c]&=~bit[a];}}}
  const qok=Array.from({length:8192},(_,m)=>qds.some(q=>(m&q)===q));
  const key=(h,l)=>String.fromCharCode(h,...l.slice().sort((a,b)=>a-b));
  const row=s=>{const a=Array.from(s,x=>x.charCodeAt(0));return [a.shift(),a];};
  const todo=new Set(), chosen=[];let nodes=0,leaves=0;const hist={};
  function dfs(cand,hm){nodes++;if(chosen.length===12){leaves++;const pat=ts.map((_,i)=>chosen.filter(x=>Math.floor(x/27)===i).length).join(",");hist[pat]=(hist[pat]||0)+1;for(const q of qds)if((q&hm)===q){const k=key(q,chosen);if(todo.has(k))throw Error("duplicate");todo.add(k);}return;}
    while(pop(cand)+chosen.length>=12){const i=low(cand);cand^=bit[i];let h=hm&~ban[i][i],cc=cand&pair[i];for(const j of chosen){h&=~ban[i][j];cc&=tr[i][j];}if(qok[h]){chosen.push(i);dfs(cc,h);chosen.pop();}}
  }
  for(let c=0;c<4;c++)for(let e=c;e<4;e++){let mask=0n;for(let i=0;i<108;i++)if(good[i]&&(Math.floor(i/27)===c||(e>c&&Math.floor(i/27)>=e)))mask|=bit[i];const a=27*c;if(!good[a])continue;chosen.length=0;chosen.push(a);mask&=pair[a];let h=8191&~ban[a][a];if(e>c){const j=27*e;if(!(mask&bit[j]))continue;chosen.push(j);h&=~(ban[j][j]|ban[j][a]);mask&=pair[j]&tr[a][j];}if(qok[h])dfs(mask,h);}
  const total=todo.size;
  // Use a generating set rather than all scalar maps. Explicitly verify the induced orbit bijections.
  const maps=[];
  const map=f=>{const p=reps.map(x=>label[norm[f(x)]]),h=hs.map(x=>hi[norm[f(x)]]);if(p.some(x=>x<0)||h.some(x=>x<0)||new Set(p).size!==108||new Set(h).size!==13)throw Error("permutation");for(const x of points)if(label[norm[f(x)]]!==p[label[x]])throw Error("orbit image");maps.push([p,h]);};
  const scalar=(l,m,e)=>{const s=mul(mul(l,l),inv(m));map(x=>mul(s,x%9)+9*(e*(Math.floor(x/9)%3)%3)+27*mul(l,Math.floor(x/27)%9)+243*mul(m,Math.floor(x/243)));};
  if(!d){scalar(4,1,1);scalar(1,4,1);scalar(1,1,2);for(const e of [1,3])map(x=>fadd(x%9,mul(e,Math.floor(x/9)%3))+9*(Math.floor(x/9)%3)+27*(Math.floor(x/27)%9)+243*Math.floor(x/243));}
  else{scalar(cube(mul(4,4)),4,1);scalar(2,1,2);}
  map(x=>cube(x%9)+9*(Math.floor(x/9)%3)+27*cube(Math.floor(x/27)%9)+243*cube(Math.floor(x/243)));
  const translate=(h,l,a,c)=>{const u1=Math.floor(a%27/3),u2=Math.floor(c%27/3),v1=a%3,v2=c%3;return key(h,l.map(i=>{const t=ts[Math.floor(i/27)],r=t%3,s=Math.floor(t/3);const u=fadd(Math.floor(i%27/3),fadd(mul((2*r)%3,u1),mul((2*s)%3,u2)));return 27*Math.floor(i/27)+3*u+(i%3+6-r*v1-s*v2)%3;}));};
  const classSizes={},certs=[];let visited=0;
  while(todo.size){const root=todo.values().next().value;todo.delete(root);const queue=[root];
    const take=k=>{if(todo.delete(k))queue.push(k);};
    for(let qi=0;qi<queue.length;qi++){let [h,l]=row(queue[qi]);for(const a of l.filter(x=>x<27))for(const c of l.filter(x=>x>=27&&x<54))take(translate(h,l,a,c));
      for(const [p,hh] of maps){const z=l.map(i=>p[i]);let k=0;for(let i=0;i<13;i++)if(h>>i&1)k|=1<<hh[i];take(translate(k,z,z.find(x=>x<27),z.find(x=>x>=27&&x<54)));}}
    visited+=queue.length;classSizes[queue.length]=(classSizes[queue.length]||0)+1;
    // Independent mandatory H clash test. Enumerate span(r,x,y) by short pairs.
    const [h,l]=row(root),s=hs.filter((_,i)=>h>>i&1);for(const x of points)if(l.includes(label[x]))s.push(x);
    const S=new Uint8Array(N);for(const x of s)S[x]=1;
    if(s.length!==112)throw Error("cap size");
    const badH=new Uint8Array(N);for(const x of hs)if(!S[x])badH[x]=1;
    let certificate=null;
    // Every exterior orbit is represented by reps; fixed H directions excluded.
    for(const r of reps){const rn=norm[r];if(S[rn])continue;let ok=false;const unique=new Set();
      for(let i=0;i<112&&!ok;i++)for(let j=i+1;j<112;j++){const x=s[i],y=s[j],a=norm[add[x][y]],c=norm[add[x][neg[y]]];if(S[a]||S[c])throw Error("cap violation");if(a===rn||c===rn)continue;
        // P has four directions in the plane span(x,y), nine in the coset r+span(x,y).
        const p=[x,y,a,c];for(const i1 of [0,x,neg[x]])for(const j1 of [0,y,neg[y]])p.push(norm[add[rn][add[i1][j1]]]);
        if(p.reduce((sum,z)=>sum+S[z],0)!==4)continue;
        if(!p.some(z=>badH[z])){ok=true;break;}
        unique.add(p.sort((a,b)=>a-b).join(","));
      }
      if(!ok){certificate={h,l,r:rn,candidates:unique.size,multiplicity:queue.length};break;}
    }
    if(!certificate)throw Error("unexcluded class "+JSON.stringify({h,l}));certs.push(certificate);
  }
  return {b,d,nodes,leaves,total,hist,visited,classes:certs.length,classSizes,counts:certs.reduce((o,c)=>(o[c.candidates]=(o[c.candidates]||0)+1,o),{}),certs};
}
const b=Number(process.argv[2]),d=Number(process.argv[3]); console.log(JSON.stringify(verify(b,d)));
