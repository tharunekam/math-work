#!/usr/bin/env node
'use strict';
const fs=require('node:fs'),crypto=require('node:crypto');
const [tapePath]=process.argv.slice(2);
const raw=fs.readFileSync(tapePath);
if(crypto.createHash('sha256').update(raw).digest('hex')!=='e9fb041c0b28e03cf45ecde3041bd8b73b5bb61075b313c3b6c2b769f53fbf5f')throw Error('source AP tape');
const originalRows=function rows(){
  let rs=[];
  for(let d=1;d<=138;d++)for(let a=0;a+2*d<278;a++)rs.push([-(1+a),-(1+a+d),-(1+a+2*d)]);
  for(let d=1;d<=17;d++)for(let a=0;a+16*d<278;a++)rs.push(Array.from({
    length:17
  },(_,j)=>1+a+j*d));
  for(let d=1;d<=139;d++)rs.push([-(279-2*d),-(279-d)]);
  rs.push([-278],[-277],Array.from({
    length:15
  },(_,k)=>262+k));
  return rs
}
;
const sampleStates=function sample(rows,g,raw,interval){
  const p=rows.filter(r=>r[0]>0),neg=rows.filter(r=>r[0]<0),bits=Array.from({
    length:279
  },(_,i)=>1n<<BigInt(i)),pair=Array(279).fill(0n),tri=Array.from({
    length:279
  },()=>Array(279).fill(0n));
  let u=0n;
  for(let r of neg){
    let a=r.map(x=>-x);
    if(a.length===1)u|=bits[a[0]];
    else if(a.length===2){
      pair[a[0]]|=bits[a[1]];
      pair[a[1]]|=bits[a[0]]
    }
    else for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)tri[a[i]][a[j]]|=bits[a[3-i-j]]
  }
  const mask=p.map(r=>r.reduce((v,x)=>v|bits[x],0n)),red=[];
  let rm=0n,blue=u;
  for(const x of g)if(x<0)blue|=bits[-x];
  function more(bs,x){
    if(bs&bits[x])throw Error('bad red');
    let b=bs|pair[x];
    for(const y of red)b|=tri[x][y];
    return b
  }
  for(const x of g)if(x>0){
    blue=more(blue,x);
    red.push(x);
    rm|=bits[x]
  }
  let cur=0,conflicts=0,forced=0,branch=0;
  let trail=[],snapshot=[];
  function go(bs,rs){
    if(2*cur>=raw.length)throw Error('short certificate');
    let e=(raw[2*cur]|raw[2*cur+1]<<8)-1,offset=cur;
    cur++;
    if(!p[e]||(mask[e]&rs))throw Error('invalid AP');
    let avail=mask[e]&~bs,sz=0;
    while(avail){
      sz++;
      avail&=avail-1n
    }
    let snapshotItem=null;
    if(sz>=2&&offset%interval===0){
      snapshotItem={
        offset,original_options:sz,guard:g.concat(trail),red:rs.toString(16),blue:bs.toString(16)
      };
      snapshot.push(snapshotItem)
    }
    let n=0,base=trail.length;
    for(let x of p[e]){
      if(bs&bits[x])continue;
      n++;
      let b=more(bs,x);
      red.push(x);
      trail.push(x);
      go(b,rs|bits[x]);
      trail.pop();
      red.pop();
      bs|=bits[x];
      trail.push(-x)
    }
    trail.length=base;
    if(snapshotItem)snapshotItem.span=cur-offset;
    if(!n)conflicts++;
    else if(n===1)forced++;
    else branch++
  }
  go(blue,rm);
  if(cur*2!==raw.length)throw Error('extra certificate');
  return {
    snapshot,verified_words:cur,conflicts,forced,branch
  }
}
;
const firstPass=function jointScreen(states,rows,options={
}){
  const specs=[[62,4,[1,2,3,4]],[69,5,[2]],[73,5,[1,2,3]],[85,6,[1,2,3]],[102,8,[1,2]]],bit=Array.from({
    length:279
  },(_,i)=>1n<<BigInt(i)),window=[];
  for(const [w,k,steps] of specs)for(const d of steps)for(let a=0;a+d*(w-1)<278;a++){
    const pts=Array.from({
      length:w
    },(_,i)=>1+a+d*i);
    window.push({
      a,d,w,k,pts,m:pts.reduce((x,i)=>x|bit[i],0n)
    })
  }
  const tri=Array.from({
    length:279
  },()=>Array(279).fill(0n)),pair=Array(279).fill(0n);
  for(const row of rows){
    if(row[0]>=0)continue;
    const a=row.map(x=>-x);
    if(a.length===2){
      pair[a[0]]|=bit[a[1]];
      pair[a[1]]|=bit[a[0]]
    }
    if(a.length===3)for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)tri[a[i]][a[j]]|=bit[a[3-i-j]]
  }
  const limit=options.maxNodes??2500,cap=options.cap??48,maxU=options.maxU??20,maxW=options.maxW??30,stats={
    states:0,examined:0,eligible:0,completeWindows:0,statesPaired:0,pairs:0,disjoint:0,overlap:0,exactBoth:0,sat:0,unknown:0,noPairs:[],singleEmpty:[],crossUnits:[],unknownPairs:[]
  };
  const pc=x=>{
    let n=0;
    while(x){
      x&=x-1n;
      n++
    }
    return n
  };
  for(const st of states){
    stats.states++;
    const r=BigInt('0x'+st.red),b=BigInt('0x'+st.blue),red=[];
    for(let i=1;i<=278;i++)if(bit[i]&r)red.push(i);
    const bad=pair.map((ms,i)=>red.reduce((m,j)=>m|tri[i][j],ms));
    const pool=[];
    for(const w of window){
      stats.examined++;
      let d=w.k-pc(r&w.m);
      if(d<=0)continue;
      const q=w.m&~(b|r),U=pc(q);
      if(U<d){
        stats.singleEmpty.push({
          offset:st.offset,w:[w.a,w.d,w.w,w.k],d,U
        });
        continue
      }
      if(U>maxU||d<1)continue;
      stats.eligible++;
      pool.push({
        w,d,q,U
      })
    }
    pool.sort((u,v)=>(u.U-u.d)-(v.U-v.d)||v.d-u.d);
    const lists=[];
    for(const z of pool.slice(0,maxW)){
      const cand=z.w.pts.filter(i=>!!(z.q&bit[i])),found=[],sel=[];
      let visits=0,trunc=false;
      function go(start,blocked,picked){
        if(++visits>limit||found.length>=cap){
          trunc=true;
          return
        }
        if(sel.length===z.d){
          found.push({
            m:picked,b:blocked
          });
          return
        }
        for(let j=start;j<cand.length-(z.d-sel.length)+1&&!trunc;j++){
          const x=cand[j];
          if(blocked&bit[x])continue;
          let more=blocked|bad[x];
          for(const v of sel)more|=tri[v][x];
          sel.push(x);
          go(j+1,more,picked|bit[x]);
          sel.pop()
        }
      }
      go(0,0n,0n);
      if(!trunc)stats.completeWindows++;
      if(!found.length&&!trunc){
        if(stats.singleEmpty.length<40)stats.singleEmpty.push({
          offset:st.offset,w:[z.w.a,z.w.d,z.w.w,z.w.k],d:z.d,U:z.U
        });
        continue
      }
      if(found.length)lists.push({
        ...z,found,trunc
      })
    }
    if(lists.length>=2)stats.statesPaired++;
    for(let i=0;i<lists.length;i++)for(let j=0;j<i;j++){
      const x=lists[i],y=lists[j];
      if(x.w.w===y.w.w&&x.w.d===y.w.d&&x.q===y.q&&x.d===y.d)continue;
      stats.pairs++;
      if(x.w.m&y.w.m)stats.overlap++;
      else stats.disjoint++;
      if(!x.trunc&&!y.trunc)stats.exactBoth++;
      let ok=false;
      for(const A of x.found){
        if(y.found.some(B=>!(A.m&B.b)&&!(B.m&A.b))){
          ok=true;
          break
        }
      }
      if(ok)stats.sat++;
      else if(x.trunc||y.trunc){
        stats.unknown++;
        stats.unknownPairs.push({
          offset:st.offset,x:[x.w.a,x.w.d,x.w.w,x.w.k],y:[y.w.a,y.w.d,y.w.w,y.w.k]
        })
      }
      else stats.noPairs.push({
        offset:st.offset,w1:[x.w.a,x.w.d,x.w.w,x.w.k],w2:[y.w.a,y.w.d,y.w.w,y.w.k],choices:[x.found.length,y.found.length],red:st.red,blue:st.blue
      })
    }
  }
  return {
    ...stats,windowCount:window.length,settings:{
      limit,cap,maxU,maxW
    }
  }
}
;
const retryPair=function jointScreen(states,rows,options={
}){
  const specs=[[62,4,[1,2,3,4]],[69,5,[2]],[73,5,[1,2,3]],[85,6,[1,2,3]],[102,8,[1,2]]],bit=Array.from({
    length:279
  },(_,i)=>1n<<BigInt(i)),window=[];
  for(const [w,k,steps] of specs)for(const d of steps)for(let a=0;a+d*(w-1)<278;a++){
    const pts=Array.from({
      length:w
    },(_,i)=>1+a+d*i);
    window.push({
      a,d,w,k,pts,m:pts.reduce((x,i)=>x|bit[i],0n)
    })
  }
  const tri=Array.from({
    length:279
  },()=>Array(279).fill(0n)),pair=Array(279).fill(0n);
  for(const row of rows){
    if(row[0]>=0)continue;
    const a=row.map(x=>-x);
    if(a.length===2){
      pair[a[0]]|=bit[a[1]];
      pair[a[1]]|=bit[a[0]]
    }
    if(a.length===3)for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)tri[a[i]][a[j]]|=bit[a[3-i-j]]
  }
  const limit=options.maxNodes??2500,cap=options.cap??48,maxU=options.maxU??20,maxW=options.maxW??30,stats={
    states:0,examined:0,eligible:0,completeWindows:0,statesPaired:0,pairs:0,disjoint:0,overlap:0,exactBoth:0,sat:0,unknown:0,noPairs:[],singleEmpty:[],crossUnits:[],unknownPairs:[],witness:[]
  };
  const pc=x=>{
    let n=0;
    while(x){
      x&=x-1n;
      n++
    }
    return n
  };
  for(const st of states){
    stats.states++;
    const r=BigInt('0x'+st.red),b=BigInt('0x'+st.blue),red=[];
    for(let i=1;i<=278;i++)if(bit[i]&r)red.push(i);
    const bad=pair.map((ms,i)=>red.reduce((m,j)=>m|tri[i][j],ms));
    const pool=[];
    for(const w of window){
      if(!options.byState[st.offset]?.has([w.a,w.d,w.w,w.k].join()))continue;
      stats.examined++;
      let d=w.k-pc(r&w.m);
      if(d<=0)continue;
      const q=w.m&~(b|r),U=pc(q);
      if(U<d){
        stats.singleEmpty.push({
          offset:st.offset,w:[w.a,w.d,w.w,w.k],d,U
        });
        continue
      }
      if(U>maxU||d<1)continue;
      stats.eligible++;
      pool.push({
        w,d,q,U
      })
    }
    pool.sort((u,v)=>(u.U-u.d)-(v.U-v.d)||v.d-u.d);
    const lists=[];
    for(const z of pool.slice(0,maxW)){
      const cand=z.w.pts.filter(i=>!!(z.q&bit[i])).sort((a,b)=>((a*419+st.offset*311)%997)-((b*419+st.offset*311)%997)),found=[],sel=[];
      let visits=0,trunc=false;
      function go(start,blocked,picked){
        if(++visits>limit||found.length>=cap){
          trunc=true;
          return
        }
        if(sel.length===z.d){
          found.push({
            m:picked,b:blocked
          });
          return
        }
        for(let j=start;j<cand.length-(z.d-sel.length)+1&&!trunc;j++){
          const x=cand[j];
          if(blocked&bit[x])continue;
          let more=blocked|bad[x];
          for(const v of sel)more|=tri[v][x];
          sel.push(x);
          go(j+1,more,picked|bit[x]);
          sel.pop()
        }
      }
      go(0,0n,0n);
      if(!trunc)stats.completeWindows++;
      if(!found.length&&!trunc){
        if(stats.singleEmpty.length<40)stats.singleEmpty.push({
          offset:st.offset,w:[z.w.a,z.w.d,z.w.w,z.w.k],d:z.d,U:z.U
        });
        continue
      }
      if(found.length)lists.push({
        ...z,found,trunc
      })
    }
    if(lists.length>=2)stats.statesPaired++;
    for(let i=0;i<lists.length;i++)for(let j=0;j<i;j++){
      const x=lists[i],y=lists[j];
      const key=[x.w,y.w].map(w=>[w.a,w.d,w.w,w.k].join()).sort().join("|");
      if(!options.pairMap[st.offset]?.has(key))continue;
      if(x.w.w===y.w.w&&x.w.d===y.w.d&&x.q===y.q&&x.d===y.d)continue;
      stats.pairs++;
      if(x.w.m&y.w.m)stats.overlap++;
      else stats.disjoint++;
      if(!x.trunc&&!y.trunc)stats.exactBoth++;
      let ok=false;
      for(const A of x.found){
        const B=y.found.find(B=>!(A.m&B.b)&&!(B.m&A.b));
        if(B){
          stats.witness.push({
            offset:st.offset,windows:key,redMask:(A.m|B.m).toString(16)
          });
          ok=true;
          break
        }
      }
      if(ok)stats.sat++;
      else if(x.trunc||y.trunc){
        stats.unknown++;
        stats.unknownPairs.push({
          offset:st.offset,x:[x.w.a,x.w.d,x.w.w,x.w.k],y:[y.w.a,y.w.d,y.w.w,y.w.k]
        })
      }
      else stats.noPairs.push({
        offset:st.offset,w1:[x.w.a,x.w.d,x.w.w,x.w.k],w2:[y.w.a,y.w.d,y.w.w,y.w.k],choices:[x.found.length,y.found.length],red:st.red,blue:st.blue
      })
    }
  }
  return {
    ...stats,windowCount:window.length,settings:{
      limit,cap,maxU,maxW
    }
  }
}
;
const commonReds=function jointScreen(states,rows,options={
}){
  const specs=[[62,4,[1,2,3,4]],[69,5,[2]],[73,5,[1,2,3]],[85,6,[1,2,3]],[102,8,[1,2]]],bit=Array.from({
    length:279
  },(_,i)=>1n<<BigInt(i)),window=[];
  for(const [w,k,steps] of specs)for(const d of steps)for(let a=0;a+d*(w-1)<278;a++){
    const pts=Array.from({
      length:w
    },(_,i)=>1+a+d*i);
    window.push({
      a,d,w,k,pts,m:pts.reduce((x,i)=>x|bit[i],0n)
    })
  }
  const tri=Array.from({
    length:279
  },()=>Array(279).fill(0n)),pair=Array(279).fill(0n);
  for(const row of rows){
    if(row[0]>=0)continue;
    const a=row.map(x=>-x);
    if(a.length===2){
      pair[a[0]]|=bit[a[1]];
      pair[a[1]]|=bit[a[0]]
    }
    if(a.length===3)for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)tri[a[i]][a[j]]|=bit[a[3-i-j]]
  }
  const limit=options.maxNodes??2500,cap=options.cap??48,maxU=options.maxU??20,maxW=options.maxW??30,stats={
    states:0,examined:0,eligible:0,completeWindows:0,statesPaired:0,pairs:0,disjoint:0,overlap:0,exactBoth:0,sat:0,unknown:0,noPairs:[],singleEmpty:[],crossUnits:[],singleUnits:[],jointUnitCount:0,singleUnitCount:0,matchedPairsChecked:0
  };
  const pc=x=>{
    let n=0;
    while(x){
      x&=x-1n;
      n++
    }
    return n
  };
  for(const st of states){
    stats.states++;
    const r=BigInt('0x'+st.red),b=BigInt('0x'+st.blue),red=[];
    for(let i=1;i<=278;i++)if(bit[i]&r)red.push(i);
    const bad=pair.map((ms,i)=>red.reduce((m,j)=>m|tri[i][j],ms));
    const pool=[];
    for(const w of window){
      stats.examined++;
      let d=w.k-pc(r&w.m);
      if(d<=0)continue;
      const q=w.m&~(b|r),U=pc(q);
      if(U>maxU||U<d||d<1)continue;
      stats.eligible++;
      pool.push({
        w,d,q,U
      })
    }
    pool.sort((u,v)=>(u.U-u.d)-(v.U-v.d)||v.d-u.d);
    const lists=[];
    for(const z of pool.slice(0,maxW)){
      const cand=z.w.pts.filter(i=>!!(z.q&bit[i])),found=[],sel=[];
      let visits=0,trunc=false;
      function go(start,blocked,picked){
        if(++visits>limit||found.length>=cap){
          trunc=true;
          return
        }
        if(sel.length===z.d){
          found.push({
            m:picked,b:blocked
          });
          return
        }
        for(let j=start;j<cand.length-(z.d-sel.length)+1&&!trunc;j++){
          const x=cand[j];
          if(blocked&bit[x])continue;
          let more=blocked|bad[x];
          for(const v of sel)more|=tri[v][x];
          sel.push(x);
          go(j+1,more,picked|bit[x]);
          sel.pop()
        }
      }
      go(0,0n,0n);
      if(!trunc)stats.completeWindows++;
      if(!found.length&&!trunc){
        if(stats.singleEmpty.length<40)stats.singleEmpty.push({
          offset:st.offset,w:[z.w.a,z.w.d,z.w.w,z.w.k],d:z.d,U:z.U
        });
        continue
      }
      if(found.length){
        const must=trunc?0n:found.reduce((a,item)=>a&item.m,found[0].m);
        if(must){
          stats.singleUnitCount++;
          if(stats.singleUnits.length<1500)stats.singleUnits.push({
            offset:st.offset,window:[z.w.a,z.w.d,z.w.w,z.w.k],forced:must.toString(16)
          })
        }
        lists.push({
          ...z,found,trunc,must
        })
      }
    }
    if(lists.length>=2)stats.statesPaired++;
    for(let i=0;i<lists.length;i++)for(let j=0;j<i;j++){
      const x=lists[i],y=lists[j];
      if(x.w.w===y.w.w&&x.w.d===y.w.d&&x.q===y.q&&x.d===y.d)continue;
      stats.pairs++;
      if(x.w.m&y.w.m)stats.overlap++;
      else stats.disjoint++;
      if(!x.trunc&&!y.trunc)stats.exactBoth++;
      let ok=false;
      for(const A of x.found){
        if(y.found.some(B=>!(A.m&B.b)&&!(B.m&A.b))){
          ok=true;
          break
        }
      }
      if(ok){
        stats.sat++;
        if(!x.trunc&&!y.trunc){
          const baseline=x.must|y.must;
          let joint=null;
          outer:for(const A of x.found)for(const B of y.found)if(!(A.m&B.b)&&!(B.m&A.b)){
            const u=A.m|B.m;
            joint=joint===null?u:(joint&u);
            if(joint===baseline)break outer
          }
          stats.matchedPairsChecked++;
          const extra=joint&~baseline;
          if(extra){
            stats.jointUnitCount++;
            if(stats.crossUnits.length<3000)stats.crossUnits.push({
              offset:st.offset,w1:[x.w.a,x.w.d,x.w.w,x.w.k],w2:[y.w.a,y.w.d,y.w.w,y.w.k],forced:extra.toString(16),choices:[x.found.length,y.found.length]
            })
          }
        }
      }
      else if(x.trunc||y.trunc)stats.unknown++;
      else stats.noPairs.push({
        offset:st.offset,w1:[x.w.a,x.w.d,x.w.w,x.w.k],w2:[y.w.a,y.w.d,y.w.w,y.w.k],choices:[x.found.length,y.found.length],red:st.red,blue:st.blue
      })
    }
  }
  return {
    ...stats,windowCount:window.length,settings:{
      limit,cap,maxU,maxW
    }
  }
}
;
const commonBlues=function jointScreen(states,rows,options={
}){
  const specs=[[62,4,[1,2,3,4]],[69,5,[2]],[73,5,[1,2,3]],[85,6,[1,2,3]],[102,8,[1,2]]],bit=Array.from({
    length:279
  },(_,i)=>1n<<BigInt(i)),window=[];
  for(const [w,k,steps] of specs)for(const d of steps)for(let a=0;a+d*(w-1)<278;a++){
    const pts=Array.from({
      length:w
    },(_,i)=>1+a+d*i);
    window.push({
      a,d,w,k,pts,m:pts.reduce((x,i)=>x|bit[i],0n)
    })
  }
  const tri=Array.from({
    length:279
  },()=>Array(279).fill(0n)),pair=Array(279).fill(0n);
  for(const row of rows){
    if(row[0]>=0)continue;
    const a=row.map(x=>-x);
    if(a.length===2){
      pair[a[0]]|=bit[a[1]];
      pair[a[1]]|=bit[a[0]]
    }
    if(a.length===3)for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)tri[a[i]][a[j]]|=bit[a[3-i-j]]
  }
  const limit=options.maxNodes??2500,cap=options.cap??48,maxU=options.maxU??20,maxW=options.maxW??30,stats={
    states:0,examined:0,eligible:0,completeWindows:0,statesPaired:0,pairs:0,disjoint:0,overlap:0,exactBoth:0,sat:0,unknown:0,noPairs:[],singleEmpty:[],crossUnits:[],blueForces:[],forcedWindowCount:0
  };
  const pc=x=>{
    let n=0;
    while(x){
      x&=x-1n;
      n++
    }
    return n
  };
  for(const st of states){
    stats.states++;
    const r=BigInt('0x'+st.red),b=BigInt('0x'+st.blue),red=[];
    for(let i=1;i<=278;i++)if(bit[i]&r)red.push(i);
    const bad=pair.map((ms,i)=>red.reduce((m,j)=>m|tri[i][j],ms));
    const pool=[];
    for(const w of window){
      stats.examined++;
      let d=w.k-pc(r&w.m);
      if(d<=0)continue;
      const q=w.m&~(b|r),U=pc(q);
      if(U>maxU||U<d||d<1)continue;
      stats.eligible++;
      pool.push({
        w,d,q,U
      })
    }
    pool.sort((u,v)=>(u.U-u.d)-(v.U-v.d)||v.d-u.d);
    const lists=[];
    for(const z of pool.slice(0,maxW)){
      const cand=z.w.pts.filter(i=>!!(z.q&bit[i])),found=[],sel=[];
      let visits=0,trunc=false;
      function go(start,blocked,picked){
        if(++visits>limit||found.length>=cap){
          trunc=true;
          return
        }
        if(sel.length===z.d){
          found.push({
            m:picked,b:blocked
          });
          return
        }
        for(let j=start;j<cand.length-(z.d-sel.length)+1&&!trunc;j++){
          const x=cand[j];
          if(blocked&bit[x])continue;
          let more=blocked|bad[x];
          for(const v of sel)more|=tri[v][x];
          sel.push(x);
          go(j+1,more,picked|bit[x]);
          sel.pop()
        }
      }
      go(0,0n,0n);
      if(!trunc)stats.completeWindows++;
      if(!found.length&&!trunc){
        if(stats.singleEmpty.length<40)stats.singleEmpty.push({
          offset:st.offset,w:[z.w.a,z.w.d,z.w.w,z.w.k],d:z.d,U:z.U
        });
        continue
      }
      if(found.length){
        if(!trunc){
          let forced=found.reduce((v,j)=>v&j.b,found[0].b)&~(r|b);
          if(forced){
            stats.forcedWindowCount++;
            if(stats.blueForces.length<12000)stats.blueForces.push({
              offset:st.offset,window:[z.w.a,z.w.d,z.w.w,z.w.k],blue:forced.toString(16),choices:found.length
            })
          }
        }
        lists.push({
          ...z,found,trunc
        })
      }
    }
    if(lists.length>=2)stats.statesPaired++;
    for(let i=0;i<0;i++)for(let j=0;j<i;j++){
      const x=lists[i],y=lists[j];
      if(x.w.w===y.w.w&&x.w.d===y.w.d&&x.q===y.q&&x.d===y.d)continue;
      stats.pairs++;
      if(x.w.m&y.w.m)stats.overlap++;
      else stats.disjoint++;
      if(!x.trunc&&!y.trunc)stats.exactBoth++;
      let ok=false;
      for(const A of x.found){
        if(y.found.some(B=>!(A.m&B.b)&&!(B.m&A.b))){
          ok=true;
          break
        }
      }
      if(ok)stats.sat++;
      else if(x.trunc||y.trunc)stats.unknown++;
      else stats.noPairs.push({
        offset:st.offset,w1:[x.w.a,x.w.d,x.w.w,x.w.k],w2:[y.w.a,y.w.d,y.w.w,y.w.k],choices:[x.found.length,y.found.length],red:st.red,blue:st.blue
      })
    }
  }
  return {
    ...stats,windowCount:window.length,settings:{
      limit,cap,maxU,maxW
    }
  }
}
;
const rows=originalRows(),states=sampleStates(rows,[262,249,-230,-233,-239,-242,-248,-251,-254,-260,-257,-263,266,215,-234,-238,240,-223,-226,-228,-229,-224,-225],raw,137);
if(states.verified_words!==631944||states.branch!==137965||states.snapshot.length!==1001)throw Error('replay');
const daily=firstPass(states.snapshot,rows,{maxW:65,maxU:23,cap:120,maxNodes:4000});
const byState={},pairMap={};
for(const z of daily.unknownPairs){
 (byState[z.offset]??=new Set()).add(z.x.join());byState[z.offset].add(z.y.join());
 (pairMap[z.offset]??=new Set()).add([z.x.join(),z.y.join()].sort().join('|'));
}
const retried=retryPair(states.snapshot.filter(z=>byState[z.offset]),rows,{byState,pairMap,maxU:23,cap:800,maxW:2000,maxNodes:24000});
const positive=commonReds(states.snapshot,rows,{maxW:45,maxU:21,cap:64,maxNodes:3000});
const negative=commonBlues(states.snapshot,rows,{maxU:23,cap:160,maxW:75,maxNodes:7000});
if(daily.pairs!==1595888||daily.sat!==1595561||daily.unknown!==327||daily.noPairs.length||daily.singleEmpty.length||retried.sat!==327||retried.unknown||retried.noPairs.length||positive.matchedPairsChecked!==370735||positive.jointUnitCount||negative.completeWindows!==47820||negative.forcedWindowCount)throw Error('spectrum mismatch');
console.log(JSON.stringify({nodes:states.verified_words,sampled:states.snapshot.length,compatiblePairs:daily.sat+retried.sat,singleWindowConflicts:daily.singleEmpty.length,redProjectionTests:positive.matchedPairsChecked,blueProjectionTests:negative.completeWindows},null,2));
