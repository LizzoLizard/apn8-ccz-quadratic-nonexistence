/* Independent census of the Alt3 first-side tensors (W1 x U1 -> U2*), written from first principles; shares no code with verify_c/.
   W1 basis e_r (r=0..3), A1(e0..e2) = polars of (t1t2, t0t2, t0t1) on U1, A1(e3)=0; radical of A1(W1) is e_3 in U1.
   Mixed tensor c(u,x) in U2* (4 bits), N[i] = 4x4 map u -> c(u,e_i) packed: nibble r = c(e_r,e_i).
   Valid: for every x != 0 in U1, exactly one u != 0 in W1 has A1(u)x = 0 and c(u,x) = 0 (L0+L1),
   and x -> beta_x is injective (L1: each u has a 1-dim kernel in U1). */
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
static inline unsigned A1x(unsigned r, unsigned x){ /* A1(e_r) x as vector in U1* */
  unsigned x0=x&1,x1=(x>>1)&1,x2=(x>>2)&1;
  switch(r){case 0: return (x2<<1)|(x1<<2); case 1: return x2|(x0<<2); case 2: return x1|(x0<<1); default: return 0;}
}
static inline unsigned cval(const uint16_t N[4], unsigned u, unsigned x){ unsigned v=0; for(int i=0;i<4;i++) if((x>>i)&1) for(int r=0;r<4;r++) if((u>>r)&1) v^=(N[i]>>(4*r))&15; return v; }
static inline unsigned phi(const uint16_t N[4], unsigned u, unsigned x){ unsigned a=0; for(int r=0;r<4;r++) if((u>>r)&1) a^=A1x(r,x); return a|(cval(N,u,x)<<4); }
/* returns beta_x (1..15) if exactly one, else 0 */
static inline int beta(const uint16_t N[4], unsigned x){ int b=0; for(unsigned u=1;u<16;u++) if(phi(N,u,x)==0){ if(b) return 0; b=u; } return b; }
static int valid(const uint16_t N[4]){ unsigned seen=0; for(unsigned x=1;x<16;x++){ int b=beta(N,x); if(!b||((seen>>b)&1)) return 0; seen|=1u<<b; } return 1; }
static int ok_on(const uint16_t N[4], const unsigned *xs, int n){ for(int k=0;k<n;k++) if(!beta(N,xs[k])) return 0; return 1; }
/* matrices */
static inline unsigned mv(const uint8_t c[4], unsigned v){ unsigned o=0; for(int i=0;i<4;i++) if((v>>i)&1) o^=c[i]; return o; }
static uint8_t GL[20160][4]; static int nGL=0;
static void build_gl(void){ for(unsigned m=0;m<65536;m++){ uint8_t c[4]={m&15,(m>>4)&15,(m>>8)&15,(m>>12)&15}; unsigned sp=1; int ok=1; for(int i=0;i<4&&ok;i++){ if((sp>>c[i])&1){ok=0;break;} unsigned ns=sp; for(unsigned v=0;v<16;v++) if((sp>>v)&1) ns|=1u<<(v^c[i]); sp=ns;} if(ok) memcpy(GL[nGL++],c,4);} }
static int pair_ok(const uint16_t N[4], int i, int j){ unsigned seen=0; unsigned xs[7]={1u<<i,1u<<j,(1u<<i)|(1u<<j),8,(1u<<i)|8,(1u<<j)|8,(1u<<i)|(1u<<j)|8};
  for(int k=0;k<7;k++){ int b=beta(N,xs[k]); if(!b||((seen>>b)&1)) return 0; seen|=1u<<b; } return 1; }
int main(int argc,char**argv){
  build_gl();
  long long total=0;
  static uint16_t S[3][65536]; int nS[3];
  int L0=argc>2?atoi(argv[2]):1, L1=argc>3?atoi(argv[3]):15;
  for(int l=L0;l<=L1;l++){
    /* canonical N3 with kernel <l>: choose a basis completion and map it to e0,e1,e2 */
    uint16_t N3=0; { int found=0; for(int g=0;g<nGL&&!found;g++){ if(GL[g][3]!=l) continue; /* columns c0..c3 basis of W1 with c3=l */
        /* N3 maps c_k -> e_k (k<3), c3 -> 0 ; need matrix: for basis vector e_r of W1 express in basis c */
        /* invert: find coordinates of e_r in basis c by brute force */
        for(int r=0;r<4;r++){ for(unsigned a=0;a<16;a++) if(mv(GL[g],a)==(1u<<r)){ N3|=(uint16_t)((a&7)<<(4*r)); break; } }
        found=1; } }
    uint16_t N[4]; N[3]=N3;
    for(int i=0;i<3;i++){ nS[i]=0; unsigned xs[2]={1u<<i,(1u<<i)|8}; for(unsigned m=0;m<65536;m++){ N[i]=m; if(ok_on(N,xs,2)) S[i][nS[i]++]=m; } }
    long long cnt=0;
    unsigned x01[2]={3,11}, x02[2]={5,13}, x12[2]={6,14}, x012[2]={7,15};
    int W=(nS[2]+63)/64;
    uint64_t *B0=calloc((size_t)nS[0]*W,8), *B1=calloc((size_t)nS[1]*W,8);
    for(int a=0;a<nS[0];a++){ N[0]=S[0][a]; for(int c=0;c<nS[2];c++){ N[2]=S[2][c]; if(pair_ok(N,0,2)) B0[(size_t)a*W+c/64]|=1ull<<(c%64);} }
    for(int b=0;b<nS[1];b++){ N[1]=S[1][b]; for(int c=0;c<nS[2];c++){ N[2]=S[2][c]; if(pair_ok(N,1,2)) B1[(size_t)b*W+c/64]|=1ull<<(c%64);} }
    for(int a=0;a<nS[0];a++){ N[0]=S[0][a];
      for(int b=0;b<nS[1];b++){ N[1]=S[1][b]; if(!pair_ok(N,0,1)) continue;
        for(int w=0;w<W;w++){ uint64_t m=B0[(size_t)a*W+w]&B1[(size_t)b*W+w];
          while(m){ int c=w*64+__builtin_ctzll(m); m&=m-1; N[2]=S[2][c];
            if(!ok_on(N,x012,2)) continue;
            if(valid(N)) { cnt++; if(argc>1&&atoi(argv[1])){ printf("T %d %04x %04x %04x %04x\n",l,N[0],N[1],N[2],N[3]); } } } } } }
    free(B0); free(B1);
    fprintf(stderr,"l=%2d |S|=%d,%d,%d completions=%lld\n",l,nS[0],nS[1],nS[2],cnt);
    total+=cnt*2520;
  }
  fprintf(stderr,"TOTAL valid tensors = %lld\n",total);
  return 0;
}
