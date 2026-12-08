// Complete two-block equality fibres. Site zero is physical 0; the two right blocks start at 45 and 67.
export function prepareEquality(){
  const geometry=[],lines=[];
  for(let d=1;3*d<90;d++)for(let a=0;a+3*d<90;a++){
    const q=[a,a+d,a+2*d,a+3*d];lines.push(q);
    let l=0,h=0,n=0,f=0,nearCount=0,farCount=0;
    for(const j of q){if(j<32)l|=1<<j;else if(j<45)h|=1<<(j-32);
      else if(j<67){n|=1<<(j-45);nearCount++;}else{f|=1<<(j-67);farCount++;}}
    if(farCount<4)geometry.push([l,h,n,f,nearCount,farCount]);
  }
  return function equalityFibre(left,needRight,cap){
  const low=left|0,high=Math.floor(left/2**32),U=2**22,nearFull=U-1,farFull=2**23-1;
  const pop=n=>{n-=n>>>1&0x55555555;n=(n&0x33333333)+(n>>>2&0x33333333);return ((n+(n>>>4)&0x0f0f0f0f)*0x01010101)>>>24;};
  const nearEdges=[],farRules=[];
  let nearAllowed=nearFull;
  for(const [l,h,n,f,nearCount,farCount] of geometry){
    if((low&l)!==l||(high&h)!==h)continue;
    if(!farCount){if(!nearCount)throw Error('left is not progression free');
      if(nearCount===1)nearAllowed&=~n;else if(nearCount<4)nearEdges.push(n);
    }else if(farCount<4){farRules.push([n,f,farCount]);}
  }
  const nearRules=[...new Set(nearEdges.filter(n=>(n&nearAllowed)===n))];
  const rows=farRules.filter(([n])=>(n&nearAllowed)===n);
  const right=[],stats={near_subsets:0,near_free_with_left:0,can_reach_target:0,far_candidates:0,far_internally_free:0};
  const weights=new Uint32Array(23);
  for(let near=nearAllowed;;near=(near-1)&nearAllowed){
    stats.near_subsets++;const k=pop(near),need=needRight-k;
    if(need>=0&&need<=cap[farFull]&&cap[near]===k&&!nearRules.some(e=>(near&e)===e)){
      stats.near_free_with_left++;
      let avail=farFull;const multi=[];
      for(const [n,f,card] of rows){if((n&near)!==n)continue;if(card===1)avail&=~f;else multi.push(f);}
      if(cap[avail]>=need){
        stats.can_reach_target++;
        const edges=multi.filter(f=>(f&avail)===f);
        function test(f){
          stats.far_candidates++;if(cap[f]!==need)return;stats.far_internally_free++;
          if(edges.some(e=>(f&e)===e))return;
          const known=j=>j<32?(low>>j)&1:j<45?(high>>(j-32))&1:j<67?(near>>(j-45))&1:(f>>(j-67))&1;
          for(const q of lines)if(q.every(known))throw Error('full physical replay disagrees');
          right.push(near+U*f);weights[k]++;
        }
        function combinations(live,card,missing,on){
          if(cap[on|live]<need||cap[on]<need-missing)return;
          if(!missing){test(on);return;}if(card===missing){test(on|live);return;}
          const bit=live&-live;combinations(live^bit,card-1,missing,on);
          combinations(live^bit,card-1,missing-1,on|bit);
        }
        combinations(avail,pop(avail),need,0);
      }
    }
    if(!near)break;
  }
  right.sort((a,b)=>a-b);if(new Set(right).size!==right.length)throw Error('duplicate right');
  return {left,right_weight:needRight,right,near_weight_counts:[...weights],work:stats};
}
}
