function latticeReplay() {
  function insist(x,s){if(!x)throw Error(s);}
  function gcd(a,b){a=Math.abs(a);b=Math.abs(b);while(b){[a,b]=[b,a%b];}return a;}
  function divisors(n){let ans=1,k=n;for(let p=2;p*p<=k;p++)if(k%p===0){let e=0;do{k/=p;e++;}while(k%p===0);ans*=e+1;}return ans*(k>1?2:1);}
  const result={triple_windows:[],offset_ranges:[],planar_cases:[],site_pairs:0,actual_popular_old:0};
  for(const M of [3,4,5,6,7,8,9]){
    const grid=[];for(let i=0;i<=M;i++)for(let k=0;k<=M;k++)grid.push([i,k,i*i-k*k]);
    const conics=new Map();let triples=0,line=0,split=0;
    for(let z=0;z<grid.length;z++)for(let y=0;y<z;y++)for(let x=0;x<y;x++){
      triples++;const [i,k,f]=grid[x], [i1,k1,f1]=grid[y], [i2,k2,f2]=grid[z];
      const u=i1-i,v=i2-i,w=k1-k,t=k2-k,h=f1-f,l=f2-f;
      let d=u*t-v*w,a=h*t-l*w,b=-(u*l-v*h);
      if(!d){line++;continue;}let c=a*i-b*k-d*f;
      const div=gcd(gcd(a,b),gcd(c,d))*(d<0?-1:1);a/=div;b/=div;c/=div;d/=div;
      const N=a*a-b*b-4*d*c;
      if(!N){split++;continue;}
      const row=[d,a,b,c,N];conics.set(row.join(","),row);
    }
    let incid=0,maxHits=0,maxN=0,charts=0;
    for(const [d,a,b,c,N] of conics.values()){
      const pairs=new Set();for(const [i,k,f] of grid){
        if(a*i-b*k-c!==d*f)continue;
        const lo=2*d*(i-k)-a+b,hi=2*d*(i+k)-a-b;
        insist(lo*hi===N,"observer integral factorization");
        const key=lo+","+hi;insist(!pairs.has(key),"injective factors");pairs.add(key);
      }
      const h=pairs.size;insist(h>=3&&h<=2*divisors(Math.abs(N)),"divisor bound");
      insist(Math.abs(N)<=216*M**6,"Cramer height");charts++;incid+=h;
      maxHits=Math.max(maxHits,h);maxN=Math.max(maxN,Math.abs(N));
    }
    result.triple_windows.push({M,triples,collinear:line,zero_height_difference:split,
      nondegenerate_distinct_charts:charts,old_row_matches:incid,max_hits:maxHits,max_abs_N:maxN});
  }
  for(const M of [10,20,40,60]){
    let checked=0,hitOffsets=0,maxHits=0;
    for(let d=1;d<=12;d++)for(let a=0;a<d;a++){if(gcd(a,d)!==1)continue;
      const heights=new Map();
      for(let i=-M-1;i<=M;i++)for(let k=1;k<=M;k++){
        const N=(d*k)**2-(d*i+a)**2;if(N<=0)continue;
        if(!heights.has(N))heights.set(N,[]);heights.get(N).push([i,k]);}
      for(const [N,rows] of heights){if(rows.length<2)continue;
        const seen=new Set();for(const [i,k] of rows){
          const u=d*k-(d*i+a),v=d*k+d*i+a;insist(u*v===N,"old offset factor");seen.add(u+","+v);}
        insist(seen.size===rows.length&&seen.size<=2*divisors(N),"old offset count");
        const [i,k]=rows[0],[i1,k1]=rows[1];const D=2*Math.abs(i1-i);
        insist(D>0&&D<=4*M&&(D*a)%d===0,"recover small denominator");
        checked++;hitOffsets+=rows.length;maxHits=Math.max(maxHits,rows.length);
      }
    }
    result.offset_ranges.push({M,known_shift_denominators_through:12,checked_heights:checked,hit_offsets:hitOffsets,max_hits:maxHits});
  }
  for(const m of [6,11,17,25,32])for(let trial=0;trial<5;trial++){
    const A=new Map(), B=[];function add(x,y){A.set(x+","+y,[x,y]);}
    for(let k=0;k<m;k++){if(trial===3&&k%4===1)continue;B.push(k);add(12*k,0);}
    const ys=trial===1?[0,36]:trial===2?[12,24,48]:[36,48,60];
    for(let r=0;r<ys.length;r++)for(let i=0;i<m;i++){
      if((i+r+trial)%5===3)continue; add(12*i+(trial===4?r*2:0),ys[r]);}
    const old=new Set(),full=new Map(),points=[...A.values()];
    for(let i=0;i<B.length;i++)for(let k=0;k<i;k++)old.add((12*(B[i]-B[k]))**2);
    const d2=(p,q)=>(p[0]-q[0])**2+(p[1]-q[1])**2;
    for(let i=0;i<points.length;i++)for(let k=0;k<i;k++){const d=d2(points[i],points[k]);full.set(d,(full.get(d)||0)+1);result.site_pairs++;}
    const P=[...old].filter(d=>full.get(d)>points.length);result.actual_popular_old+=P.length;
    const groups=new Map();for(const p of points){let k=p[1]+","+(p[0]%12+12)%12;if(!groups.has(k))groups.set(k,[]);groups.get(k).push(p);}
    let deficits=0,minimum=0,cross=0,sumMin=0,maxOffsets=0;
    const lines=[...groups.values()];
    for(let i=0;i<lines.length;i++){const row=lines[i], h=row.length;let used=0;
      for(let s=0;s<h;s++)for(let t=0;t<s;t++)if(P.includes(d2(row[s],row[t])))used++;
      deficits+=P.length*h-used;minimum+=Math.min(h,P.length);
      for(let k=0;k<i;k++){let offsets=new Set(),total=0;
        for(const p of row)for(const q of lines[k]){if(old.has(d2(p,q)))offsets.add(p[0]-q[0]);if(P.includes(d2(p,q)))total++;}
        if(row[0][1]===lines[k][0][1])insist(!total,"same height different cosets");
        insist(total<=offsets.size*Math.min(h,lines[k].length),"signed-offset min count");
        maxOffsets=Math.max(maxOffsets,offsets.size);sumMin+=Math.min(h,lines[k].length);cross+=total;
      }
    }
    const n=points.length,s=lines.length,p=P.length;
    insist(2*deficits>=p*minimum&&cross>=deficits&&cross<=maxOffsets*sumMin,"aggregate degree deficit");
    if(p)insist(2*p*sumMin<=Math.max(s*p,n)*minimum,"population rearrangement");
    result.planar_cases.push([m,trial,n,B.length,p,s,deficits,cross,maxOffsets]);
  }
  return result;
}

console.log(JSON.stringify(latticeReplay(),null,2));
