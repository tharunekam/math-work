'use strict';

// node quadratic_subface_descent.js
const receipt={binaryCrossTables:0, exactSamplingControls:0, literalFaces:0,
  balancedMixedFaceChecks:0, zeroWithinSet:0, literalEdgeTests:0,
  literalSquareTests:0, sharpness:[]};
function check(ok,message){if(!ok)throw Error(message);}
function pop(x){let n=0;while(x){n++;x&=x-1;}return n;}
function submasks(mask,visit){let s=mask;for(;;){visit(s);if(s===0)break;s=(s-1)&mask;}}
function choose(n,k){let ans=1;for(let j=1;j<=k;j++)ans=ans*(n-j+1)/j;return ans;}
for(let a=1;a<=4;a++)for(let b=1;b<=Math.min(a,3);b++){
  for(let tab=0;tab<2**(a*b);tab++){
    const cross=pop(tab),B=(1<<b)-1;receipt.binaryCrossTables++;
    for(let z=0;z<=b;z++) {
      let count=0,kept=0;
      submasks(B,mask=>{if(pop(mask)!==z)return;count++;for(let j=0;j<b;j++)if(mask&(1<<j))
        for(let i=0;i<a;i++)kept+=(tab>>(i*b+j))&1;});
      check(count===choose(b,z)&&kept*b===cross*z*count,'cross survival');
      check(z*(a+b) <= (2*(a+z)-(a+b))*b,'majority bound');
      receipt.exactSamplingControls++;
    }
  }
}
function family(m) {
  const X=m/2,N=2**m, xmask=(1<<X)-1, ymask=N-1-xmask;
  const edges=Array.from({length:N},()=>new Uint8Array(m));
  for(let root=0;root<N;root++){
    let active=0,linear=0;
    for(let h=0;h<X/2;h++){active+=pop((root>>(2*h))&3)%2;linear+=(root>>(2*h+1))&1;}
    const q=(active*(active-1)/2+linear)%2;
    for(let i=0;i<X;i++)edges[root][i]=(active+pop((root>>(2*Math.floor(i/2)))&3)%2+(i&1))%2;
    for(let j=X;j<m;j++)edges[root][j]=(q+pop((root&ymask)&~(1<<j)))%2;
  }
  function examine(mask,out) {
    const axes=Array.from({length:m},(_,i)=>i).filter(i=>mask&(1<<i)), k=axes.length;
    const x=pop(mask&xmask), y=k-x;
    let kept=0,empty=0;
    submasks(mask,s=>{
      const root=s|out;
      for(let u=0;u<k;u++){const i=axes[u];if(s&(1<<i))continue;
        kept+=edges[root][i];receipt.literalEdgeTests++;
        for(let v=0;v<u;v++){const j=axes[v];if(s&(1<<j))continue;
          const sides=edges[root][i]+edges[root^(1<<j)][i]+edges[root][j]+edges[root^(1<<i)][j];
          check(sides<4,'square-free on actual endpoints');
          if((i<X)===(j<X)){check(sides!==0,'no within-bank vacancy');receipt.zeroWithinSet++;}
          if(!sides)empty++;receipt.literalSquareTests++;
        }
      }
    });
    receipt.literalFaces++;
    if(x>=3&&y>=2) {
      check(2*kept===k*2**(k-1),'actual face balanced');
      check(4*empty===x*y*2**(k-2),'mixed vacancy');
      receipt.balancedMixedFaceChecks++;
    }
    if(k>m/2 && x>=3&&y>=2) {
      check(4*empty>=(m/2)*(k-m/2)*2**(k-2),'worst restriction');
      if(x===m/2&&out===0&&mask===((1<<k)-1))
        receipt.sharpness.push({n:m,dimension:k,retainedEdges:kept,emptySquares:empty});
    }
  }
  for(let mask=0;mask<N;mask++){
    const rest=(N-1)^mask, k=pop(mask);
    if(m===8)submasks(rest,out=>examine(mask,out));
    else if(mask===((1<<k)-1)||((mask*811)%191===0&&k>=5)){
      const proposed=[0,rest,rest&0x555,rest&0xaaa,rest&0x315];
      for(const out of new Set(proposed))examine(mask,out);
    }
  }
}
family(8);family(12);
console.log(JSON.stringify(receipt,null,2));
