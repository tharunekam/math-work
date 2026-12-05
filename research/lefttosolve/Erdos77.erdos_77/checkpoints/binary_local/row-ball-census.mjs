function ballTests(maxOrder=6){
 const total={graphs:0,anchor_radius_checks:0,positive_tight:0,c5_exception:false};
 function pop(mask){let n=0;while(mask){mask&=mask-1;n++;}return n;}
 for(let n=0;n<=maxOrder;n++){const all=(1<<n)-1,lim=2**(n*(n-1)/2);
  for(let code=0;code<lim;code++){const adj=new Int32Array(n);for(let i=0;i<n;i++)for(let j=0;j<i;j++)if(code>>(i*(i-1)/2+j)&1){adj[i]|=1<<j;adj[j]|=1<<i;}
   const red=new Uint8Array(all+1),blue=new Uint8Array(all+1);for(let m=1;m<=all;m++){const x=m&-m,v=31-Math.clz32(x),rest=m^x;red[m]=Math.max(red[rest],1+red[rest&adj[v]]);blue[m]=Math.max(blue[rest],1+blue[rest&~adj[v]]);}
   const a=Math.max(1,red[all]-1),b=Math.max(1,blue[all]-1),p=Math.max(a,b);total.graphs++;
   for(let v=0;v<n;v++)for(let D=0;D<=Math.max(0,n-2);D++){let u=0,w=0,countRed=0,countBlue=0,actualCost=0,nr=0,nb=0;
    for(let y=0;y<n;y++)if(y!==v){const delta=pop((adj[y]^adj[v])&all&~(1<<v)&~(1<<y));if(delta>D)continue;actualCost+=delta;
      if(adj[v]>>y&1){u++;nr|=1<<y;}else{w++;nb|=1<<y;}
    }
    for(let x=0;x<n;x++)for(let y=0;y<x;y++){if((nr>>x&1)&&(nr>>y&1)&&!(adj[x]>>y&1))countRed++;if((nb>>x&1)&&(nb>>y&1)&&(adj[x]>>y&1))countBlue++;}
    const inside=2*(countRed+countBlue)+u*w;
    if(u*u>a*(2*countRed+u)||w*w>b*(2*countBlue+w)||inside>actualCost||actualCost>D*(u+w))throw Error('direct count or Turan certificate failed');
    const close=u+w,den=p===1?3:1,num=p===1?4:p;if(den*close>num*(D+1))throw Error('external ball bound failed');
    if(close>0&&den*close===num*(D+1)){total.positive_tight++;if(n===5&&p===1&&D===2&&close===4)total.c5_exception=true;}
    total.anchor_radius_checks++;
   }
  }
 }return total;
}
console.log(JSON.stringify(ballTests(),null,2));
