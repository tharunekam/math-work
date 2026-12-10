"use strict";
function replay(){
  const check=(x,m)=>{if(!x)throw Error(m)};
  const out={schema:1,graphs:{},repair_checks:0,disjoint_pairs:0,face_interactions:0,full_faces:0,positive_add_vacancy:0,positive_delete_vacancy:0,negative_mixed_vacancy:0,correction_checks:0,priced_bounds:0,thinning_checks:0,independent_add_pairs:0,independent_add_deletion_bound:0,triple_families:0,triple_subset_checks:0};
  const pop=x=>{let z=0;for(x>>>=0;x;x=(x&(x-1))>>>0)z++;return z};
  let seed=0x3bdb3517;const rand=()=>{seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0};
  for(let n=2;n<=4;n++){
    const N=1<<n,edges=[],index=new Map(),faces=[],opp=[];
    for(let i=0;i<n;i++)for(let x=0;x<N;x++)if(!(x&(1<<i))){index.set(i*N+x,edges.length);edges.push([x,x^(1<<i)])}
    const E=edges.length,bit=i=>(1<<i)>>>0;
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<N;x++)if(!(x&((1<<i)|(1<<j)))){
      const a=index.get(i*N+x),b=index.get(i*N+(1<<j^x)),c=index.get(j*N+x),d=index.get(j*N+(1<<i^x));
      faces.push((bit(a)|bit(b)|bit(c)|bit(d))>>>0);opp.push((bit(a)|bit(b))>>>0,(bit(c)|bit(d))>>>0);
    }
    const stats=g=>{let v=0,c=0;for(const f of faces){const q=(g&f)>>>0;if(q===f)c++;if(!q)v++}return {v,c}};
    const oppFree=g=>opp.every(f=>((g&f)>>>0)!==f);
    const gs=[];
    if(n<=3){for(let g=0;g<2**E;g++)if(!stats(g).c)gs.push(g)}
    else for(let q=0;q<24;q++){let order=Array.from({length:E},(_,i)=>i);for(let j=E-1;j>0;j--){const k=rand()%(j+1);[order[j],order[k]]=[order[k],order[j]]}let g=0;for(const i of order){if(rand()%5===0)continue;let h=(g|bit(i))>>>0;if(!stats(h).c)g=h}gs.push(g)}
    out.graphs[n]=gs.length;
    const diff=[];
    function make(start,m,vs,k){if(k>0)diff.push({m:m>>>0,vs});if(k===(n===4?2:3))return;for(let i=start;i<E;i++){let [u,v]=edges[i];make(i+1,(m|bit(i))>>>0,vs|(1<<u)|(1<<v),k+1)}}
    make(0,0,0,0);
    const pairs=[];for(let a=0;a<diff.length;a++)for(let b=a+1;b<diff.length;b++)if(!(diff[a].vs&diff[b].vs))pairs.push([a,b]);
    const cache=n<=3?Array.from({length:2**E},(_,g)=>stats(g)):null;
    const stat=g=>cache?cache[g]:stats(g);
    for(const g of gs){
      const v0=stat(g).v,e0=pop(g);
      const rr=diff.map(({m,vs})=>{const h=(g^m)>>>0,s=stat(h);if(s.c)return null;out.repair_checks++;return {m,vs,add:(m&~g)>>>0,del:(m&g)>>>0,v:s.v,e:pop(h)-e0}});
      function interaction(A,B){
        let C=0,P=0,D=0,M=0,undo=0;
        for(const f of faces){
          const a=(A.m&f)>>>0,b=(B.m&f)>>>0;
          if(!a||!b)continue;
          check(pop(a)===1&&pop(b)===1&&opp.includes((a|b)>>>0),"opposite cross changes");
          const oa=!!(a&g),ob=!!(b&g),rest=(f&~(a|b))>>>0;
          const old=(g&rest)>>>0;
          if(!oa&&!ob&&old===rest){C++;undo=(undo|a)>>>0}
          if(!old){if(!oa&&!ob)P++;else if(oa&&ob)D++;else M++}
          out.face_interactions++;
        }
        return {C,P,D,M,undo};
      }
      function verify(A,B,I,count){
        const h=(g^A.m^B.m)>>>0,s=stat(h),fix=(h&~I.undo)>>>0,t=stat(fix);
        check(s.c===I.C,"full count");check(s.v===A.v+B.v-v0+I.P+I.D-I.M,"vacancy cross formula");
        check(!t.c&&pop(I.undo)<=I.C,"cover correction");
        check(pop(h)-e0===A.e+B.e,"cardinality additivity");
        for(const l of [0,1,4,12]){
          const ga=(n-1)*A.e-l*(A.v-v0),gb=(n-1)*B.e-l*(B.v-v0);
          const L=(n-1)*(1+l)*I.C+l*(I.P+I.D);
          const actual=(n-1)*(pop(fix)-e0)-l*(t.v-v0);
          check(actual>=ga+gb-L,"literal repaired score");
          if(count)out.priced_bounds++;
          if(ga>=0&&gb>=0){
            const a=1+((A.m>>>0)%3),b=1+((B.m>>>0)%3);
            const expected=ga*a*(3-b)+gb*b*(3-a)+actual*a*b;
            check(expected>=3*a*ga+3*b*gb-a*b*L,"thinned expected score");
            check(2*expected>=6*a*ga+6*b*gb-(a*a+b*b)*L,"Young exposure bound");
            if(count)out.thinning_checks++;
          }
        }
        if(count){
          out.disjoint_pairs++;out.full_faces+=I.C;out.positive_add_vacancy+=I.P;out.positive_delete_vacancy+=I.D;out.negative_mixed_vacancy+=I.M;out.correction_checks++;
          if(oppFree((A.add|B.add)>>>0)){out.independent_add_pairs++;check(!I.C&&!I.P,"masked additions");check(I.D<=(n-1)*Math.min(pop(A.del),pop(B.del)),"deletion degree");out.independent_add_deletion_bound++}
        }
      }
      for(const [a,b] of pairs){const A=rr[a],B=rr[b];if(A&&B)verify(A,B,interaction(A,B),true)}
      if(n>=3){
        const valid=rr.filter(x=>x);
        for(let trial=0;trial<3;trial++){
          const family=[];let vs=0;
          for(let tries=0;tries<60&&family.length<3;tries++){
            const R=valid[rand()%valid.length];if(R&&!(R.vs&vs)){family.push(R);vs|=R.vs}
          }
          if(family.length!==3)continue;
          out.triple_families++;
          const I=[interaction(family[0],family[1]),interaction(family[0],family[2]),interaction(family[1],family[2])];
          for(let mask=0;mask<8;mask++){
            let h=g,v=v0,e=0,C=0,P=0,D=0,M=0,undo=0;
            for(let i=0;i<3;i++)if(mask&(1<<i)){const R=family[i];h=(h^R.m)>>>0;v+=R.v-v0;e+=R.e}
            for(let p=0;p<3;p++){const [a,b]=[[0,1],[0,2],[1,2]][p];if((mask&(1<<a))&&(mask&(1<<b))){const j=I[p];C+=j.C;P+=j.P;D+=j.D;M+=j.M;undo=(undo|j.undo)>>>0}}
            const s=stat(h),fix=(h&~undo)>>>0,t=stat(fix);
            check(s.c===C&&s.v===v+P+D-M&&pop(h)-e0===e,"triple interaction formula");
            check(!t.c&&pop(undo)<=C,"triple correction");
            for(const l of [0,1,4,12])check((n-1)*(pop(fix)-e0)-l*(t.v-v0)>=(n-1)*e-l*(v-v0)-(n-1)*(1+l)*C-l*(P+D),"triple score");
            out.triple_subset_checks++;
          }
        }
      }
    }
  }
  return out;
}
console.log(JSON.stringify(replay()));
