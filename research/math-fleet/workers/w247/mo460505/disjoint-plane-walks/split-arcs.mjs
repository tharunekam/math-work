import {readFileSync} from 'node:fs'

function read(path) {
  return JSON.parse(readFileSync(new URL('../direction-design-reconstruction/' + path, import.meta.url), 'utf8'))
}

function develop(base,permutations){
 const blocks=new Map;
 for(const p of permutations)for(const b of base){const r=b.map(x=>p[x]).sort((a,b)=>a-b);blocks.set(r.join(),r);}
 return [...blocks.values()];
}
function models(){
 const raw=read('historical-bases.json'),labels=Array.from({length:66},(_,i)=>i);
 const zagG=Array.from({length:13},(_,g)=>labels.map(x=>x===0?0:1+13*Math.floor((x-1)/13)+(x-1+g)%13));
 const bhrG=Array.from({length:20},(_,g)=>labels.map(x=>x<60?20*Math.floor(x/20)+10*((Math.floor((x%20)/10)+Math.floor(g/10))%2)+(x%10+g%10)%10:x<65?60+(x-60+g)%5:65));
 const out=raw.zagreb.map((z,i)=>({name:'Zagreb '+(i+1),B:develop(z,zagG),gens:[zagG[1]],weightHoles:false}));
 out.push({name:'BHR',B:develop(raw.bhr,bhrG),gens:[bhrG[1],bhrG[10]],weightHoles:true});
 for(const [name,file] of [['A4','direction-design-1.json'],['V4','klein-four-design.json']]){
  const x=read('../new-direction-designs/'+file);out.push({name,B:x.blocks,gens:x.generators,weightHoles:true});
 }
 return out;
}

for(const {name,B} of models()){
 const m=B.map(b=>Array.from({length:66},(_,x)=>Number(b.includes(x))))
 const piv=[];let rank=0
 for(let x=0;x<66;x++){
  let k=rank;while(k<143 && m[k][x]===0)k++
  if(k===143)continue
  ;[m[k],m[rank]]=[m[rank],m[k]]
  if(m[rank][x]===2)for(let i=x;i<66;i++)m[rank][i]=2*m[rank][i]%3
  for(let j=0;j<143;j++)if(j!==rank&&m[j][x]){
    const coeff=(3-m[j][x])%3;for(let i=x;i<66;i++)m[j][i]=(m[j][i]+coeff*m[rank][i])%3
  }
  piv.push(x);rank++
 }
 const free=Array.from({length:66},(_,x)=>x).filter(x=>!piv.includes(x))
 const hist={},constantWeight={},arcTypes={}
 if(free.length<15){const a=Array(66).fill(0);
    function visit(k){if(k===free.length){for(let j=0;j<rank;j++)a[piv[j]]=(3-free.reduce((s,i)=>(s+m[j][i]*a[i])%3,0))%3
       const n=a.filter(x=>x!==0).length;hist[n]=(hist[n]??0)+1;
       if(a.every(x=>x!==2)){
         constantWeight[n]=(constantWeight[n]??0)+1;
         if(n===27){
          const triple=B.map(q=>q.filter(x=>a[x])).filter(q=>q.length)
          if(triple.length!==117||triple.some(q=>q.length!==3))throw Error('bad arc')
          const pts=Array.from({length:66},(_,i)=>i).filter(i=>a[i]), N=Array.from({length:66},()=>new Int8Array(66).fill(-1))
          for(const [x,y,z] of triple)for(const [i,j,k] of [[x,y,z],[y,z,x],[z,x,y]])N[i][j]=N[j][i]=k
          const sub=new Set,clo={},grids={}
          for(let i=0;i<27;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
            const seeds=[pts[i],pts[j],pts[k]],C=seeds.slice()
            for(let t=0;t<C.length;t++)for(let u=0;u<t;u++){const z=N[C[t]][C[u]];if(!C.includes(z))C.push(z);}
            clo[C.length]=(clo[C.length]??0)+1;sub.add(C.sort((x,y)=>x-y).join(','))
          }
          let pasch=0
          for(const [x,y,z] of triple)for(const t of pts)if(t!==x&&t!==y&&t!==z&&N[N[x][t]][N[y][t]]===z)pasch++
          const cls=JSON.stringify({pasch:pasch/4,closures:clo,subsystemsByThree:sub.size})
          arcTypes[cls]=(arcTypes[cls]??0)+1
         }
       }
       return;}for(let c=0;c<3;c++){a[free[k]]=c;visit(k+1)}}
    visit(0)
 }
 console.log(JSON.stringify({name,rank,free:free.length,hist,constantWeight,arcTypes}))
}
