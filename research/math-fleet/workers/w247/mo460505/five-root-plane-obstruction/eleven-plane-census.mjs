import assert from 'node:assert/strict';

const noncyclicRows = [[0,1,2],[0,3,4],[0,5,6],[0,7,8],[0,9,10],[0,11,12],[1,3,5],[3,7,9],[2,3,11],[3,6,8],[3,10,12],[2,4,6],[2,5,7],[2,8,10],[2,9,12],[1,6,9],[6,7,12],[6,10,11],[4,5,10],[1,7,10],[4,7,11],[4,8,9],[1,4,12],[1,8,11],[5,8,12],[5,9,11]];

function templates(){const cyc=[];for(let i=0;i<13;i++)for(const base of [[0,1,4],[0,2,7]])cyc.push(base.map(j=>(i+j)%13));return [noncyclicRows,cyc].map(rows=>{const t=Array.from({length:13},(_,i)=>Array.from({length:13},(_,j)=>i===j?i:-1));for(const [a,b,c]of rows)for(const[x,y,z]of[[a,b,c],[a,c,b],[b,c,a]])t[x][y]=t[y][x]=z;if(t.flat().some(j=>j<0))throw Error();const seed=[0,1,Array.from({length:13},(_,i)=>i).find(i=>i!==0&&i!==1&&i!==t[0][1])],q=seed.slice(),arr=[];for(let j=0;j<q.length;j++)for(let i=0;i<j;i++){const z=t[q[i]][q[j]];if(!q.includes(z)){arr.push([i,j]);q.push(z);}}
const aut=[];for(let a=0;a<13;a++)for(let b=0;b<13;b++)if(a!==b)for(let c=0;c<13;c++)if(![a,b,t[a][b]].includes(c)){const f=[a,b,c],m=Array(13);for(const[i,j]of arr)f.push(t[f[i]][f[j]]);if(new Set(f).size!==13)continue;for(let i=0;i<13;i++)m[q[i]]=f[i];if(rows.every(([u,v,w])=>t[m[u]][m[v]]===m[w]))aut.push(m);}const roots=[];for(let i=0;i<13;i++)if(!roots.some(j=>aut.some(m=>m[j]===i)))roots.push(i);return {rows,t,aut,roots};});}

function rootedLayouts(T){const perms=[];function perm(q){if(q.length===6){perms.push(q);return;}for(let i=0;i<6;i++)if(!q.includes(i))perm([...q,i]);}perm([]);return T.map(({roots,rows,t,aut})=>{const ans=[];for(const r of roots){const rays=rows.filter(e=>e.includes(r)).map(e=>e.filter(x=>x!==r).sort((a,b)=>a-b)),stab=aut.filter(f=>f[r]===r);for(let rayperm of perms)for(let b=0;b<8;b++){const F=Array(13);F[r]=0;for(let i=0;i<6;i++){const j=rayperm[i],sg=j===1?b&1:j===2?b>>1&1:j===4?b>>2&1:0;F[rays[i][0]]=1+2*j+sg;F[rays[i][1]]=2+2*j-sg;}const key=s=>String.fromCharCode(...s);let min=key(F);const own=min;for(const a of stab){const m=a.map(i=>F[i]),flip=[1,7,11].map(j=>m.indexOf(j)>m.indexOf(j+1));for(let i=0;i<13;i++){let x=m[i];if(x&&flip[x<=6?0:x<=10?1:2])m[i]=x%2?x+1:x-1;}if(key(m)<min)min=key(m);}if(own===min)ans.push(F);}}return ans;});}

function unrestricted(rows,perm,dist){const N=67,D=[[0,0],[0,1],[0,3],[1,0],[1,dist],[2,0]],M=Array.from({length:11},(_,g)=>[0,...D.flatMap(([k,x])=>[1+22*k+(x+g)%11,12+22*k+(x+g)%11])]),tab=new Int16Array(N*N).fill(-1),bits=new Int16Array(N),sets=M.map(h=>new Set(h));for(let g=0;g<11;g++){for(const x of M[g])bits[x]|=1<<g;for(const q of rows){const[a,b,c]=q.map(i=>M[g][perm[i]]);for(const[x,y,z]of[[a,b,c],[a,c,b],[b,c,a]]){if(tab[N*x+y]>=0&&tab[N*x+y]!==z)throw Error();tab[N*x+y]=tab[N*y+x]=z;}}}const mark=new Uint32Array(N),Q=new Uint8Array(15),hits=new Uint8Array(11);let stamp=0;for(const q of rows){const[a,b,v]=q.map(i=>M[0][perm[i]]);for(let c=1;c<N;c++)if(!sets[0].has(c)){stamp++;Q[0]=a;Q[1]=b;Q[2]=c;mark[a]=mark[b]=mark[c]=stamp;let n=3;const active=bits[a]|bits[b]|bits[c];hits.fill(0);for(let k=0;k<11;k++)if(active>>k&1)hits[k]=Number(sets[k].has(a))+Number(sets[k].has(b))+Number(sets[k].has(c));let contained=bits[a]&bits[b]&bits[c];for(let i=0;i<n;i++)for(let j=0;j<i;j++){const z=tab[N*Q[i]+Q[j]];if(z<0||mark[z]===stamp)continue;Q[n++]=z;mark[z]=stamp;if(n===14)return 'fourteen';contained&=bits[z];for(let bs=bits[z];bs;bs&=bs-1){const k=31-Math.clz32(bs&-bs);hits[k]++;if((contained>>k&1)||hits[k]<3)continue;if(hits[k]>3)return 'overlap';const H=[];for(let h=0;h<n;h++)if(bits[Q[h]]>>k&1)H.push(Q[h]);if(tab[N*H[0]+H[1]]!==H[2])return 'overlap';}}}}return 'survives';}

const templatesData = templates();
const labelings = rootedLayouts(templatesData);
assert.deepEqual(templatesData.map(x => x.aut.length), [6,39]);
assert.deepEqual(labelings.map(x => x.length), [12480,1920]);
const expectedPasses = [[1156,1122],[175,150]];
for (const [type, layouts] of labelings.entries()) {
  for (const distance of [4,5]) {
    const counts = {};
    for (const labeling of layouts) {
      const outcome = unrestricted(templatesData[type].rows, labeling, distance);
      counts[outcome] = (counts[outcome] || 0) + 1;
    }
    assert.equal(counts.survives, expectedPasses[type][distance-4]);
    console.log(JSON.stringify({type,distance,counts}));
  }
}
