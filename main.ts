import{mkdirSync as M,readdirSync as R,readFileSync as F,writeFileSync as W}from'node:fs';
const I=process.env.MAKEFUN_INPUT_DIR||'/input',O=process.env.MAKEFUN_OUTPUT_DIR||'/output';
const cl=l=>l.trim()==='0'?[]:l.trim().split(' ').map(Number);
function parse(t){const L=t.trim().split('\n'),[W,H]=L[0].split(' ').map(Number);return{W,H,R:L.slice(1,1+H).map(cl),C:L.slice(1+H,1+H+W).map(cl)}}
function Solver(p){const{W,H}=p,N=W*H,mN=Math.max(W,H),mK=Math.max(...p.R.map(c=>c.length),...p.C.map(c=>c.length));
const A=new Float64Array((mK+1)*(mN+2)),P=new Float64Array((mK+1)*(mN+2)),Fm=new Float64Array((mK+1)*(mN+2)),pw=new Float64Array(mN+1),zc=new Int32Array(mN+1),df=new Float64Array(mN+1),m1=new Float64Array(mN),m0=new Float64Array(mN),cells=new Int8Array(mN),q=new Float64Array(mN);
let ops=0,nodes=0,opsCap=1e18;
const au=(d,li)=>d?p.C[li]:p.R[li],ln=d=>d?H:W,lc=d=>d?W:H,ps=(d,li,i)=>d?i*W+li:li*W+i;
function dp(c,od,n){const k=c.length,Wd=n+2;ops+=(k+1)*n*4;
for(let i=0;i<n;i++){const f=cells[i];q[i]=f===0?0:f===1?1:od?od[i]/(1+od[i]):0.5}
pw[0]=1;zc[0]=0;for(let i=0;i<n;i++){pw[i+1]=pw[i]*(q[i]||1);zc[i+1]=zc[i]+(q[i]?0:1)}
for(let b=0;b<k;b++){const cc=c[b];for(let s=0;s<=n;s++)Fm[b*Wd+s]=(s+cc>n||zc[s+cc]>zc[s])?0:(pw[s+cc]/pw[s])*(s+cc<n?1-q[s+cc]:1)}
for(let b=k;b>=0;b--){const off=b*Wd;
if(b===k){A[off+n]=1;A[off+n+1]=1;for(let i=n-1;i>=0;i--)A[off+i]=(1-q[i])*A[off+i+1]}
else{A[off+n]=0;A[off+n+1]=0;const noff=(b+1)*Wd;for(let i=n-1;i>=0;i--)A[off+i]=(1-q[i])*A[off+i+1]+(i+c[b]+1<=n+1?Fm[b*Wd+i]*A[noff+i+c[b]+1]:0)}}
const tot=A[0];if(!tot)return 0;
for(let b=0;b<=k;b++){const off=b*Wd;
if(b===0){P[off]=1;for(let i=1;i<=n;i++)P[off+i]=(1-q[i-1])*P[off+i-1]}
else{P[off]=0;const poff=(b-1)*Wd,cc=c[b-1];for(let i=1;i<=n;i++){let v=(1-q[i-1])*P[off+i-1];const s=i-cc-1;if(s>=0)v+=P[poff+s]*Fm[(b-1)*Wd+s];P[off+i]=v}}}
df.fill(0,0,n+1);
for(let b=0;b<k;b++){const off=b*Wd,noff=(b+1)*Wd,cc=c[b];for(let s=0;s+cc<=n;s++){const W=P[off+s]*Fm[b*Wd+s]*A[noff+s+cc+1];if(W){df[s]+=W;df[s+cc]-=W}}}
let run=0;
for(let i=0;i<n;i++){run+=df[i];m1[i]=run/tot;
let v0=0;for(let b=0;b<=k;b++){let qq=P[b*Wd+i];if(b>0){const s=i-c[b-1];if(s>=0&&zc[i]===zc[s])qq+=P[(b-1)*Wd+s]*(pw[i]/pw[s])}v0+=qq*A[b*Wd+i+1]}
m0[i]=(1-q[i])*v0/tot;
if(cells[i]===-1&&!m1[i]&&!m0[i])return 0}
return 1}
function prop(g,dR,dC){const inq=new Uint8Array(H+W),q2=[];
const push=(d,li)=>{const id=d?H+li:li;if(!inq[id]){inq[id]=1;q2.push(id)}};
if(dR){for(const y of dR)push(0,y);for(const x of dC)push(1,x)}else{for(let y=0;y<H;y++)push(0,y);for(let x=0;x<W;x++)push(1,x)}
while(q2.length){const id=q2.pop();inq[id]=0;const d=id>=H?1:0,li=d?id-H:id,n=ln(d);
for(let i=0;i<n;i++)cells[i]=g[ps(d,li,i)];
if(!dp(au(d,li),null,n))return 0;
for(let i=0;i<n;i++){if(cells[i]!==-1)continue;const pp=ps(d,li,i);if(!m1[i]){g[pp]=0;push(1-d,i)}else if(!m0[i]){g[pp]=1;push(1-d,i)}}}
for(let i=0;i<N;i++)if(g[i]===-1)return 2;return 1}
function bp(g,oR,oC,iters,damp,rD,cD){const lo=new Float64Array(mN),D=[rD,cD],M=[oR,oC];
for(let it=0;it<iters;it++){let mx=0,anyD=0;
for(let d=0;d<2;d++){const n=ln(d),cnt=lc(d),msg=M[d],oth=M[1-d];
for(let li=0;li<cnt;li++){if(!D[d][li])continue;D[d][li]=0;anyD=1;let any=0;
for(let i=0;i<n;i++){const pp=ps(d,li,i);cells[i]=g[pp];lo[i]=oth[pp];if(g[pp]===-1)any=1}
if(!any)continue;if(!dp(au(d,li),lo,n))return 0;
for(let i=0;i<n;i++){const pp=ps(d,li,i);if(g[pp]!==-1)continue;
let nv=(m1[i]<=0?1e-4:m0[i]<=0?1e4:(m1[i]/m0[i])/lo[i]);
nv=nv>1e4?1e4:nv<1e-4?1e-4:nv;
nv=Math.pow(msg[pp],1-damp)*Math.pow(nv,damp);
const dd=Math.abs(Math.log(nv/msg[pp]));if(dd>mx)mx=dd;msg[pp]=nv;if(dd>0.01)D[1-d][i]=1}}}
if(!anyD||mx<0.02)break}
return 1}
function dfs(g,bel,budget){nodes++;if(nodes>budget||ops>opsCap)return 2;
let st=prop(g);if(st===0)return 0;if(st===1)return g;
let best=-1,bScore=-1e18,bFirst=1;
for(let round=0;round<10;round++){const unk=[];for(let i=0;i<N;i++)if(g[i]===-1)unk.push(i);
const rU=new Int32Array(H),cU=new Int32Array(W);for(const i of unk){rU[i/W|0]++;cU[i%W]++}
unk.sort((a,b)=>Math.min(rU[a/W|0],cU[a%W])-Math.min(rU[b/W|0],cU[b%W]));
let forced=0;best=-1;bScore=-1e18;
for(const cell of unk.slice(0,56)){if(ops>opsCap)return 2;
const cnt=[0,0];let cv=-1;const pr=[];
for(const v of[0,1]){const gg=g.slice();gg[cell]=v;const s2=prop(gg,[cell/W|0],[cell%W]);
if(s2===0){cv=v;break}let c=0;for(let i=0;i<N;i++)if(g[i]===-1&&gg[i]!==-1)c++;cnt[v]=c;pr.push(gg);if(s2===1)return gg}
if(cv>=0){g[cell]=1-cv;st=prop(g,[cell/W|0],[cell%W]);if(st===0)return 0;if(st===1)return g;forced=1;break}
let ag=0;for(let i=0;i<N;i++)if(g[i]===-1&&pr[0][i]!==-1&&pr[0][i]===pr[1][i]){g[i]=pr[0][i];ag++}
if(ag){st=prop(g);if(st===0)return 0;if(st===1)return g;forced=1;break}
const sc=cnt[0]*cnt[1]+cnt[0]+cnt[1];if(sc>bScore){bScore=sc;best=cell;bFirst=Math.abs(bel[cell])>0.9?(bel[cell]>0?1:0):(cnt[1]>=cnt[0]?1:0)}}
if(!forced)break}
if(best<0)return 0;
for(const v of[bFirst,1-bFirst]){const gg=g.slice();gg[best]=v;const r=dfs(gg,bel,budget);if(r!==0)return r}
return 0}
function chkG(g){for(let d=0;d<2;d++){const n=ln(d);for(let li=0;li<lc(d);li++){for(let i=0;i<n;i++)cells[i]=g[ps(d,li,i)];if(!dp(au(d,li),null,n))return 0}}return 1}
return{W,H,N,prop,bp,dfs,chkG,get ops(){return ops},setCap(c){opsCap=c},resetNodes(){nodes=0}}}
const CF=[[30,12,.6,.05,220,0],[50,20,.5,.03,300,0],[30,12,.65,.08,220,1],[60,25,.45,.025,380,0],[30,12,.55,.04,300,1.5],[80,30,.4,.02,450,0]];
function solve(s,cap,cf,seed){const g=new Int8Array(s.N).fill(-1);let st=s.prop(g);if(st===1)return g;if(st===0)return null;
const oR=new Float64Array(s.N).fill(1),oC=new Float64Array(s.N).fill(1),bel=new Float64Array(s.N),stack=[];
if(cf[5]){let h=(seed+7919)>>>0;const rnd=()=>(h=(h*1103515245+12345)&0x7fffffff)/0x7fffffff;for(let i=0;i<s.N;i++){oR[i]=Math.exp(cf[5]*(rnd()-.5));oC[i]=Math.exp(cf[5]*(rnd()-.5))}}
const rD=new Uint8Array(s.H).fill(1),cD=new Uint8Array(s.W).fill(1);
const bt=()=>{while(stack.length){const f=stack[stack.length-1];if(!f[3]){f[3]=1;g.set(f[0]);g[f[1]]=1-f[2];oR.set(f[4]);oC.set(f[5]);rD.fill(1);cD.fill(1);if(s.prop(g,[f[1]/s.W|0],[f[1]%s.W])!==0)return 1}stack.pop()}return 0};
let rounds=0;
while(s.ops<cap){rounds++;
if(!s.bp(g,oR,oC,rounds===1?cf[0]:cf[1],cf[2],rD,cD)){if(!bt())return null;continue}
for(let i=0;i<s.N;i++){const o=oR[i]*oC[i];bel[i]=(o-1)/(o+1)}
const cand=new Int8Array(s.N);for(let i=0;i<s.N;i++)cand[i]=g[i]!==-1?g[i]:bel[i]>0?1:0;
if(s.chkG(cand))return cand;
const unk=[];for(let i=0;i<s.N;i++)if(g[i]===-1)unk.push(i);
if(!unk.length)return s.chkG(g)?g:null;
if(unk.length<=cf[4]){s.resetNodes();s.setCap(cap);const r=s.dfs(g.slice(),bel,2e4);
if(r!==0&&r!==2&&s.chkG(r))return r;
if(r===0){if(!bt())return null;continue}}
unk.sort((a,b)=>Math.abs(bel[b])-Math.abs(bel[a]));
const batch=unk.length<=cf[4]?1:Math.max(4,unk.length*cf[3]|0),dR=new Set,dC=new Set;
for(let bi=0;bi<batch;bi++){const cell=unk[bi],val=bel[cell]>0?1:0;
stack.push([g.slice(),cell,val,0,oR.slice(),oC.slice()]);
g[cell]=val;dR.add(cell/s.W|0);dC.add(cell%s.W);rD[cell/s.W|0]=1;cD[cell%s.W]=1}
st=s.prop(g,[...dR],[...dC]);if(st===1)return g;if(st===0&&!bt())return null}
return null}
function write(id,p,g){const rows=[];for(let y=0;y<p.H;y++){let r='';for(let x=0;x<p.W;x++)r+=g[y*p.W+x]===1?'#':'.';rows.push(r)}
M(O+'/'+id,{recursive:true});W(O+'/'+id+'/solution.txt',rows.join('\n')+'\n')}
const items=[];
for(const id of R(I).sort()){const p=parse(F(I+'/'+id+'/puzzle.txt','utf8')),s=Solver(p),fb=new Int8Array(s.N).fill(-1);s.prop(fb);
const fo=new Int8Array(s.N);for(let i=0;i<s.N;i++)fo[i]=fb[i]===1?1:0;write(id,p,fo);
let seed=(p.W*131+p.H*17)>>>0;for(const r of p.R)for(const v of r)seed=(seed*33+v)>>>0;
items.push({id,p,s,solved:fb.every(v=>v!==-1)&&s.chkG(fb)?fb:null,seed})}
const AC=[14e7,24e7,36e7,52e7,72e7,96e7],order=[...items].sort((a,b)=>a.s.N-b.s.N),total=1.2e9,spent=()=>items.reduce((a,x)=>a+x.s.ops,0);
for(let att=0;att<AC.length&&spent()<total;att++)for(const it of order){if(it.solved||spent()>=total)continue;
const cap=Math.min(it.s.ops+AC[att]+it.s.N*4000,it.s.ops+(total-spent()));
const r=solve(it.s,cap,CF[att%6],it.seed*(att+3));
if(r&&it.s.chkG(r)){it.solved=r;write(it.id,it.p,r)}}
