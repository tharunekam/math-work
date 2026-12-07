
function pop(value){let count=0;for(;value;value&=value-1)count++;return count;}
function vertices(mask){const out=[];for(;mask;mask&=mask-1)out.push(31-Math.clz32(mask&-mask));return out;}
function sizes(n){const count=new Uint8Array(1<<n);for(let mask=1;mask<count.length;mask++)count[mask]=1+count[mask&(mask-1)];return count;}
function boundedRows(n,ordinary,holeCount,record){
  const full=(1<<n)-1,count=sizes(n),missing=n*(n-1)*(n-2)/6-ordinary.length-holeCount;
  const domains=[],maxima=[];
  for(let vertex=0;vertex<n;vertex++){
    const conflicts=ordinary.filter(t=>t&(1<<vertex)).map(t=>t^(1<<vertex));
    const options=[],maximum=new Uint8Array(1<<n);
    for(let mask=0;mask<=full;mask++){
      if(!(mask&(1<<vertex))&&conflicts.every(pair=>(mask&pair)!==pair)){
        const forks=count[mask]*(count[mask]-1)/2;
        options.push({mask,forks});maximum[mask]=forks;
      }else{
        for(let bits=mask;bits;bits&=bits-1)maximum[mask]=Math.max(maximum[mask],maximum[mask^(bits&-bits)]);
      }
    }
    options.sort((a,b)=>b.forks-a.forks);
    domains.push(options);maxima.push(maximum);
  }
  const row=Array(n).fill(0),allowed=Array.from({length:n},(_,i)=>full^(1<<i));
  let nodes=0,assignments=0;
  function visit(undecided,forks){
    nodes++;
    if(!undecided){if(forks===missing){assignments++;record(row.slice());}return;}
    let cap=forks;
    for(let bits=undecided;bits;bits&=bits-1){const i=31-Math.clz32(bits&-bits);cap+=maxima[i][allowed[i]];}
    if(cap<missing)return;
    let vertex=-1,best=10000,ownFloor=0;
    for(let bits=undecided;bits;bits&=bits-1){
      const i=31-Math.clz32(bits&-bits),floor=missing-cap+maxima[i][allowed[i]];
      let compatible=0;
      for(const option of domains[i]){
        if(option.forks<floor)break;
        if(!(option.mask&~allowed[i])&&++compatible>=best)break;
      }
      if(compatible<best){vertex=i;best=compatible;ownFloor=floor;}
    }
    const rest=undecided^(1<<vertex);
    for(const option of domains[vertex]){
      if(option.forks<ownFloor)break;
      if(option.mask&~allowed[vertex])continue;
      row[vertex]=option.mask;const changed=[];
      for(let bits=option.mask&rest;bits;bits&=bits-1){
        const i=31-Math.clz32(bits&-bits);
        if(allowed[i]&(1<<vertex)){allowed[i]^=1<<vertex;changed.push(i);}
      }
      visit(rest,forks+option.forks);
      for(const i of changed)allowed[i]|=1<<vertex;
    }
  }
  visit(full,0);return {nodes,assignments};
}


function population(mask){let c=0;for(;mask;mask&=mask-1)c++;return c;}
function enumerateW(ordinary,rows,target,index) {
  const n=9,full=511,degrees=Array.from({length:n},(_,v)=>ordinary.filter(t=>t&(1<<v)).length);
  const newDegree=target-ordinary.length;
  if(newDegree!==18&&newDegree!==19)throw Error("W maximum deletion root");
  const minDegree=newDegree,maxDegree=21;
  const count=new Uint8Array(512);
  for(let m=1;m<=511;m++)count[m]=1+count[m&(m-1)];
  const inRows=Array.from({length:n},(_,v)=>rows.reduce((mask,row,i)=>mask|((row&(1<<v))?1<<i:0),0));
  const prior=ordinary.map(t=>{const a=[];for(let b=t;b;b&=b-1)a.push(31-Math.clz32(b&-b));return a;});
  const sum=new Uint8Array(512);
  for(let m=1;m<=511;m++){const bit=m&-m,v=31-Math.clz32(bit);sum[m]=sum[m^bit]+count[rows[v]];}
  const stats={index,parentEdges:ordinary.length,target,eligibleIncomingSize:0,degreeChoices:0,k4Free:0},children=[];
  for(let incoming=0;incoming<=511;incoming++){
    const remain=36-newDegree-sum[incoming];
    if(remain<0)continue;
    const covered=rows.map((row,v)=>(inRows[v]&incoming)|((incoming&(1<<v))?row:0));
    const base=degrees.map((d,v)=>d+8-count[covered[v]]);
    for(let k=0;k<=9;k++){
      if(k*(k-1)/2!==remain)continue;
      stats.eligibleIncomingSize++;
      let required=0,optional=0,bad=false;
      for(let v=0;v<n;v++){
        const no=base[v]>=minDegree&&base[v]<=maxDegree;
        const withDegree=base[v]-k+1;
        const yes=!(incoming&(1<<v))&&withDegree>=minDegree&&withDegree<=maxDegree;
        if(!no&&!yes){bad=true;break;}
        if(yes){if(no)optional|=1<<v;else required|=1<<v;}
      }
      if(bad||count[required]>k)continue;
      for(let subset=optional;;subset=(subset-1)&optional){
        const outgoing=required|subset;
        if(count[outgoing]===k){
          stats.degreeChoices++;
          let tetrahedron=false;
          for(const [a,b,c]of prior){
            if((covered[a]&((1<<b)|(1<<c)))||(covered[b]&(1<<c))||count[outgoing&((1<<a)|(1<<b)|(1<<c))]>=2)continue;
            tetrahedron=true;break;
          }
          if(!tetrahedron){
            stats.k4Free++;
            const child=ordinary.slice();
            for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)
              if(!(covered[a]&(1<<b))&&!((outgoing&(1<<a))&&(outgoing&(1<<b))))child.push(512|(1<<a)|(1<<b));
            const childRows=rows.map((r,v)=>r|((incoming&(1<<v))?512:0)).concat([outgoing]);
            const childDegrees=base.map((d,v)=>d-((outgoing&(1<<v))?k-1:0)).concat([newDegree]);
            if(child.length!==target||childDegrees.some(d=>d<18||d>21))throw Error("W check");
            children.push({ordinary:child,rows:childRows,degrees:childDegrees});
          }
        }
        if(!subset)break;
      }
    }
  }
  return {stats,children};
}

function extendMarkedV(W){
  function pop(mask){let n=0;for(;mask;mask&=mask-1)n++;return n;}
  const z=65-W.ordinary.length;
  if(z!==0&&z!==1)throw Error("W ordinary size");
  const n=10,full=1023,rows=W.rows,s=W.degrees.map(d=>d-18),count=new Uint8Array(1024);
  for(let m=1;m<=full;m++)count[m]=1+count[m&(m-1)];
  const inRows=Array.from({length:10},(_,v)=>rows.reduce((b,r,j)=>b|((r&(1<<v))?1<<j:0),0));
  const sum=new Uint8Array(1024);
  for(let m=1;m<=full;m++){const bit=m&-m,i=31-Math.clz32(bit);sum[m]=sum[m^bit]+count[rows[i]];}
  const oldTriples=W.ordinary.map(mask=>{const v=[];for(let bits=mask;bits;bits&=bits-1)v.push(31-Math.clz32(bits&-bits));return {mask,v};});
  const stats={z,eligibleIncomingSize:0,markedDegrees:0,pairings:0,k4Free:0},children=[];
  for(let incoming=0;incoming<=full;incoming++){
    const need=14-z-sum[incoming];if(need<0)continue;
    const covered=rows.map((r,v)=>(inRows[v]&incoming)|((incoming&(1<<v))?r:0));
    const base=covered.map(m=>count[m]);
    for(let k=0;k<=10;k++){
      if(k*(k-1)/2!==need)continue;
      stats.eligibleIncomingSize++;
      function valid(v,f){return f===s[v]-1||f===s[v]||f===s[v]+2||f===s[v]+3;}
      let required=0,optional=0,bad=false;
      for(let v=0;v<n;v++){
        const no=valid(v,base[v]),yes=!(incoming&(1<<v))&&valid(v,base[v]+k-1);
        if(!no&&!yes){bad=true;break;}
        if(yes){if(no)optional|=1<<v;else required|=1<<v;}
      }
      if(bad||count[required]>k)continue;
      for(let subset=optional;;subset=(subset-1)&optional){
        const outgoing=required|subset;
        if(count[outgoing]===k){
          const marks=[],ab=[],remaining=[];
          for(let v=0;v<n;v++){
            const f=base[v]+((outgoing&(1<<v))?k-1:0),h=f<=s[v]?1:0;
            if(h)marks.push(v);
            const m=s[v]+3-f-3*h;
            if(m!==0&&m!==1)throw Error("Mab force");
            ab.push(m);remaining.push(s[v]-m);
          }
          if(marks.length===4&&ab.reduce((a,b)=>a+b,0)===5-z&&remaining.every(x=>x>=0&&x<=2)){
            stats.markedDegrees++;
            const [a,b,c,d]=marks;
            const pairings=[[[a,b],[c,d]],[[a,c],[b,d]],[[a,d],[b,c]]];
            for(const pair of pairings){
              const holeMask=pair.map(([i,j])=>(1<<i)|(1<<j));
              if(pair.some(([i,j])=>(covered[i]&(1<<j))||((outgoing&(1<<i))&&(outgoing&(1<<j)))))continue;
              stats.pairings++;
              let badQuad=false;
              for(const {mask,v:[i,j,l]}of oldTriples){
                if((covered[i]&((1<<j)|(1<<l)))||(covered[j]&(1<<l))||count[outgoing&mask]>=2)continue;
                if(holeMask.some(p=>(mask&p)===p))continue;
                badQuad=true;break;
              }
              if(!badQuad){
                stats.k4Free++;
                const edges=W.ordinary.slice();
                for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
                  const p=(1<<i)|(1<<j);
                  if((covered[i]&(1<<j))||((outgoing&(1<<i))&&(outgoing&(1<<j)))||holeMask.includes(p))continue;
                  edges.push(1024|p);
                }
                if(edges.length!==94)throw Error("V ordinary size");
                children.push({ordinary:edges,rows:rows.map((r,v)=>r|((incoming&(1<<v))?1024:0)).concat([outgoing]),holes:holeMask.map(p=>1024|p),ab,remaining,z});
              }
            }
          }
        }
        if(!subset)break;
      }
    }
  }
  return {stats,children};
}

function growMarkedEight(eight,index,searchV=true,recordW=()=>{}){
  const n=8,full=255,pairs=[];
  const cnt=new Uint8Array(256);for(let m=1;m<256;m++){cnt[m]=cnt[m&(m-1)]+1;if(cnt[m]===2)pairs.push(m);}
  const pairInside=new Uint32Array(256);
  for(let m=0;m<256;m++)for(let j=0;j<pairs.length;j++)if((m&pairs[j])===pairs[j])pairInside[m]|=1<<j;
  const allPairs=(1<<28)-1;
  const incidence=Array.from({length:8},(_,i)=>allPairs^pairInside[255^(1<<i)]);
  const forbidden=eight.map(t=>pairInside[t]),degree=Array.from({length:8},(_,v)=>eight.filter(t=>t&(1<<v)).length);
  const stats={index,E8:eight.length,rows8:0,nodes8:0,eligible9:0,k4Free9:0,minRoot9:0,distinctLabelled9:0,Wchoices64:0,Wchoices65:0,W64:0,W65:0,Vdegree64:0,Vdegree65:0,Vpair64:0,Vpair65:0,V64:0,V65:0};
  const witness=[],seen=new Set();
  const rowCounts=boundedRows(8,eight,0,rows=>{
    const cover=new Uint32Array(256);
    for(let m=1;m<256;m++){
      const bit=m&-m,v=31-Math.clz32(bit);
      cover[m]=cover[m^bit]|(pairInside[rows[v]|bit]&incidence[v]);
    }
    for(let incoming=0;incoming<=255;incoming++){
      const available=255^incoming;
      for(let outgoing=available;;outgoing=(outgoing-1)&available){
        const link=allPairs&~(pairInside[outgoing]|cover[incoming]);
        const newDegree=population(link),E9=eight.length+newDegree;
        if((E9===45||E9===46)&&newDegree*9<=3*E9){
          stats.eligible9++;
          if(!forbidden.some(triple=>(link&triple)===triple)){
            stats.k4Free9++;
            if(degree.every((d,v)=>d+population(link&incidence[v])>=newDegree)){
              stats.minRoot9++;
              const childRows=rows.map((r,v)=>r|((incoming&(1<<v))?256:0)).concat([outgoing]);
              const key=childRows.join(",");
              if(!seen.has(key)){
                seen.add(key);stats.distinctLabelled9++;
                const child=eight.concat(pairs.flatMap((p,j)=>(link&(1<<j))?[p|256]:[]));
                for(const target of E9===45?[64]:[64,65]){
                  const growth=enumerateW(child,childRows,target,index);
                  stats["Wchoices"+target]+=growth.stats.degreeChoices;
                  stats["W"+target]+=growth.children.length;
                  if(searchV)for(const W of growth.children){
                    recordW(W);const V=extendMarkedV(W);stats["Vdegree"+target]+=V.stats.markedDegrees;stats["Vpair"+target]+=V.stats.pairings;stats["V"+target]+=V.stats.k4Free;
                    for(const hit of V.children)witness.push({index,W,V:hit});
                  }
                }
              }
            }
          }
        }
        if(!outgoing)break;
      }
    }
  });
  stats.rows8=rowCounts.assignments;stats.nodes8=rowCounts.nodes;
  return {stats,witness};
}

module.exports={growMarkedEight,enumerateW,extendMarkedV};
