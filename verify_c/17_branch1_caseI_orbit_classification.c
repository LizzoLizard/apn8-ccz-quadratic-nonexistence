// Branch 1 Case I re-check: GL4 x GL4 orbits (M -> G M H) of 4D subspaces S of M4(F2) whose 15 nonzero
// elements all have rank 3 with pairwise distinct left kernels.
// Method: every S contains a 2D subspace; enumerate all S containing a Stab(C0)-orbit rep R_k = <C0,r_k>
// of 2D valid subspaces, then union-find with (a) re-rooting every (2D T, root C) of S onto some R_k,
// (b) Stab(C0) ∩ Stab(R_k). Components = orbits (rigorous: any two equivalent S, S' in the table are joined).
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint16_t M16;
static int rk(M16 m){uint8_t pv[4]={0};int r=0;for(int i=0;i<4;i++){uint8_t v=(m>>(4*i))&15;while(v){int b=31-__builtin_clz(v);if(pv[b])v^=pv[b];else{pv[b]=v;r++;break;}}}return r;}
static M16 mul(M16 A, M16 B){ M16 o=0; for(int i=0;i<4;i++){uint8_t a=(A>>(4*i))&15,row=0; for(int k=0;k<4;k++) if(a>>k&1) row^=(B>>(4*k))&15; o|=(M16)row<<(4*i);} return o;}
static M16 INV[65536];
static uint8_t lk[65536], isr3[65536];
static M16 GLs[20160]; static int nGL=0;
static M16 RG[65536],RH[65536]; static uint8_t have[65536];
static M16 SG[20000],SH[20000]; static int ns=0;
static M16 C0=0x0421;
static int compat(M16 b){ if(!b||b==C0||!isr3[b]||!isr3[b^C0]) return 0; return lk[b]!=lk[C0] && lk[b^C0]!=lk[C0] && lk[b]!=lk[b^C0]; }
static int pk[65536]; static M16 PG[65536],PH[65536]; // b -> k and element mapping b to r_k or r_k^C0 (fixing C0)
static M16 R[4096]; static int nR=0;
typedef struct { M16 e[16]; } Key;
#define HS (1<<24)
static Key *tab; static int *used; static int nS=0; static int *uf; static int *slot;
static void sortk(M16 *s){ for(int i=1;i<16;i++){M16 x=s[i];int j=i;while(j>0&&s[j-1]>x){s[j]=s[j-1];j--;}s[j]=x;} }
static uint64_t hh(const Key*k){uint64_t h=1469598103934665603ULL; const uint64_t*w=(const uint64_t*)k->e; for(int i=0;i<4;i++){h^=w[i];h*=1099511628211ULL; h^=h>>29;} return h;}
static int foa(Key k,int add){ uint64_t h=hh(&k)&(HS-1); while(used[h]){ if(!memcmp(tab[h].e,k.e,32)) return used[h]-1; h=(h+1)&(HS-1);} if(!add) return -1; tab[h]=k; used[h]=++nS; return nS-1;}
static int fnd(int x){while(uf[x]!=x){uf[x]=uf[uf[x]];x=uf[x];}return x;}
static void uni(int a,int b){a=fnd(a);b=fnd(b);if(a!=b)uf[a]=b;}
static void span(const M16 *b,int d, M16 *e){ for(int s=0;s<(1<<d);s++){M16 x=0; for(int i=0;i<d;i++) if(s>>i&1) x^=b[i]; e[s]=x;} }
static int valid(const M16 *e,int n){ int seen=0; for(int s=1;s<n;s++){ if(!isr3[e[s]]) return 0; int l=lk[e[s]]; if(seen>>l&1) return 0; seen|=1<<l;} return 1;}
static Key act(const M16 *e, M16 G, M16 H){ Key k; for(int s=0;s<16;s++) k.e[s]=mul(mul(G,e[s]),H); sortk(k.e); return k; }
int main(){
  for(int m=0;m<65536;m++){ int r=rk(m); if(r==4) GLs[nGL++]=m; isr3[m]=(r==3);
    if(r==3) for(int x=1;x<16;x++){uint8_t s=0; for(int i=0;i<4;i++) if(x>>i&1) s^=(m>>(4*i))&15; if(!s){lk[m]=x;break;}} }
  for(int i=0;i<nGL;i++) for(int j=0;j<nGL;j++) if(mul(GLs[i],GLs[j])==0x8421){INV[GLs[i]]=GLs[j];break;}
  int nr3=0; for(int m=0;m<65536;m++) nr3+=isr3[m];
  for(int g=0;g<nGL;g++){ M16 T=mul(GLs[g],C0); for(int h=0;h<nGL;h++){ M16 X=mul(T,GLs[h]);
      if(!have[X]){have[X]=1; RG[X]=INV[GLs[g]]; RH[X]=INV[GLs[h]];}
      if(X==C0){SG[ns]=GLs[g];SH[ns]=GLs[h];ns++;} } }
  int nh=0; for(int m=0;m<65536;m++) nh+=have[m];
  printf("rank3=%d reached=%d |Stab(C0)|=%d (expect %d)\n", nr3, nh, ns, 20160*20160/37800);
  memset(pk,-1,sizeof pk);
  for(int b=1;b<65536;b++) if(compat(b) && pk[b]<0){ int k=nR; R[nR++]=b;
      for(int s=0;s<ns;s++){ M16 b2=mul(mul(SG[s],b),SH[s]); if(pk[b2]<0){ pk[b2]=k; pk[b2^C0]=k; PG[b2]=INV[SG[s]]; PH[b2]=INV[SH[s]]; PG[b2^C0]=PG[b2]; PH[b2^C0]=PH[b2]; } } }
  int ncomp=0; for(int b=0;b<65536;b++) ncomp+=compat(b);
  printf("compatible b: %d ; Stab(C0)-orbits of 2D valid subspaces through C0: %d\n", ncomp, nR);
  tab=calloc(HS,sizeof(Key)); used=calloc(HS,sizeof(int));
  static M16 L[65536];
  for(int k=0;k<nR;k++){ int nl=0; M16 b3[3]={C0,R[k],0}; M16 e8[8];
    for(int m=1;m<65536;m++){ if(!isr3[m]) continue; b3[2]=m; span(b3,3,e8); int z=0; for(int s=1;s<8;s++) if(!e8[s]) z=1; if(!z&&valid(e8,8)) L[nl++]=m; }
    long added=0;
    for(int i=0;i<nl;i++) for(int j=i+1;j<nl;j++){ M16 b[4]={C0,R[k],L[i],L[j]}; Key K; span(b,4,K.e); int z=0; for(int s=1;s<16;s++) if(!K.e[s]) z=1; if(z||!valid(K.e,16)) continue; sortk(K.e); int before=nS; foa(K,1); added+=(nS>before); }
    printf("k=%d r=0x%04x |L|=%d new subspaces=%ld\n", k, R[k], nl, added); fflush(stdout); }
  printf("table size %d\n", nS); fflush(stdout);
  uf=malloc(nS*sizeof(int)); slot=malloc(nS*sizeof(int)); for(int i=0;i<nS;i++) uf[i]=i;
  for(long h=0;h<HS;h++) if(used[h]) slot[used[h]-1]=h;
  // Stab_k
  static int stk[4096][2048]; static int nst[4096];
  for(int k=0;k<nR;k++){ nst[k]=0; for(int s=0;s<ns;s++){ M16 x=mul(mul(SG[s],R[k]),SH[s]); if(x==R[k]||x==(R[k]^C0)) stk[k][nst[k]++]=s; } }
  for(int id=0;id<nS;id++){ const M16 *e=tab[slot[id]].e;
    for(int a=1;a<16;a++) for(int c=1;c<16;c++) if(a!=c){ M16 C=e[a], y=e[c];
        M16 G1=RG[C],H1=RH[C]; M16 y1=mul(mul(G1,y),H1); if(pk[y1]<0){printf("BUG compat\n");return 1;}
        M16 G=mul(PG[y1],G1), H=mul(H1,PH[y1]); Key K=act(e,G,H); int j=foa(K,0); if(j<0){printf("BUG reroot\n");return 1;} uni(id,j); }
    for(int k=0;k<nR;k++){ int in=0; for(int s=1;s<16;s++) if(e[s]==R[k]) in=1; if(!in) continue;
      for(int t=0;t<nst[k];t++){ int s=stk[k][t]; Key K=act(e,SG[s],SH[s]); int j=foa(K,0); if(j<0){printf("BUG stab\n");return 1;} uni(id,j);} } }
  int nc=0; int *cid=malloc(nS*sizeof(int)), *rep=malloc(nS*sizeof(int)), *csz=calloc(nS,sizeof(int)); for(int i=0;i<nS;i++) cid[i]=-1;
  for(int i=0;i<nS;i++){int r=fnd(i); if(cid[r]<0){cid[r]=nc; rep[nc]=i; nc++;} csz[cid[r]]++;}
  printf("ORBITS: %d\n", nc);
  int ncr=0,nlin=0;
  for(int c=0;c<nc;c++){ const M16 *e=tab[slot[rep[c]]].e; int common=0xfffe;
    for(int s=1;s<16;s++){ int rkm=0; for(int y=1;y<16;y++){int z=1; for(int i=0;i<4;i++) if(__builtin_parity(((e[s]>>(4*i))&15)&y)) z=0; if(z) rkm|=1<<y;} common&=rkm; }
    int lin=1; for(int a=1;a<16;a++) for(int b=1;b<16;b++) if(a!=b){ if(lk[e[a]^e[b]]!=(lk[e[a]]^lk[e[b]])) lin=0; }
    ncr+=!!common; nlin+=lin;
    printf("orbit %2d: %7d table members | common right kernel=%s | linear left-kernel map=%s\n", c, csz[c], common?"YES":"no", lin?"YES":"no"); }
  printf("SUMMARY: %d orbits, %d with common right kernel, %d linear-kernel, %d other\n", nc, ncr, nlin, nc-ncr-nlin);
  M16 O[10][4]={{0x4017,0x232a,0x1280,0x0421},{0x4017,0x239a,0x1280,0x0421},{0x4083,0x2b98,0x1280,0x0421},{0x4086,0x28ca,0x1280,0x0421},{0x41a0,0x2ae2,0x1028,0x0421},{0x41a5,0x28c0,0x1028,0x0421},{0x41a5,0x29dd,0x1028,0x0421},{0x4845,0x2bfd,0x1028,0x0421},{0x484d,0x2a89,0x1028,0x0421},{0x6410,0x4201,0x8024,0x0846}};
  for(int o=0;o<10;o++){ M16 e[16]; span(O[o],4,e); if(!valid(e,16)){printf("ORB9[%d] invalid!\n",o);continue;}
    M16 C=e[1], y=e[2]; M16 G1=RG[C],H1=RH[C]; M16 y1=mul(mul(G1,y),H1); M16 G=mul(PG[y1],G1), H=mul(H1,PH[y1]);
    Key K=act(e,G,H); int j=foa(K,0); printf("ORB9[%d] -> orbit %d\n",o, j<0?-1:cid[fnd(j)]); }
}
