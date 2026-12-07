function privateWindow(window,perSite,limit){
  const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;};
  const pow=(a,e,p)=>{let r=1;while(e){if(e%2)r=r*a%p;a=a*a%p;e=Math.floor(e/2);}return r;};
  const composite=new Uint8Array(limit+1),pr=[];
  for(let p=2;p<=limit;p++)if(!composite[p]){pr.push(p);for(let j=p*p;j<=limit;j+=p)composite[j]=1;}
  const families=[{A:740,k:136,u:199,D:2391},{A:35730,k:12460,u:83338,D:83339}];
  const sites=[];for(let j=0;j<window;j++)for(let f=0;f<2;f++)sites.push({f,j});
  const chosen=[],used=new Set();let start=2n,step=1n;
  const value=(site,base,p)=>{const f=families[site.f],ord=p-1;
    const e=(f.k+(f.u%ord)*((base+site.j)%ord))%ord;return (f.A%p)*pow(10,e,p)%p;};
  for(let repeat=0;repeat<perSite;repeat++)for(let row=0;row<sites.length;row++){
    const site=sites[row],f=families[site.f];let found=false;
    for(const p of pr){if(used.has(p)||p===2||p===5||2391%p===0||83339%p===0)continue;
      const ord=p-1,n0=Number(start%BigInt(ord)),s0=Number(step%BigInt(ord));
      const g=pow(10,f.u%ord*s0%ord,p);let v=value(site,n0,p);
      if(v===0)continue;
      const max=ord/gcd(ord,s0);
      for(let k=0;k<Math.min(max,400);k++){
        if(v===p-1){const target=(n0+s0*k)%ord;
          if(sites.every((other,i)=>i===row||value(other,target,p)!==p-1)){
            start+=step*BigInt(k);step*=BigInt(max);used.add(p);
            chosen.push({family:site.f,offset:site.j,prime:p,shift:k});found=true;break;
          }
        }
        const vn=v*g%p;if(vn===v)break;v=vn;
      }
      if(found)break;
    }
    if(!found)throw Error('no private prime at row='+row+' and repeat='+repeat);
  }
  return {window,perSite,initial_start:2,start:String(start),step:String(step),search_limit:limit,
   certificate:chosen,scope:'all translated sites of both registered quotient families at a common nonnegative index'};
}
console.log(JSON.stringify(privateWindow(128,4,600000)));
