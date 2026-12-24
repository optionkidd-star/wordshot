/* WORDSHOT · 合成音效（WebAudio，无外部素材） */
const Sound = (() => {
  let ctx = null;
  let master = null;
  let noiseBuf = null;
  const MASTER = 0.55;

  function init() {
    if (ctx) {
      if (ctx.state === 'suspended') ctx.resume();
      return;
    }
    const AC = window.AudioContext || window.webkitAudioContext;
    if (!AC) return;
    ctx = new AC();
    const comp = ctx.createDynamicsCompressor();
    comp.threshold.value = -16;
    comp.knee.value = 22;
    comp.ratio.value = 6;
    comp.attack.value = 0.003;
    comp.release.value = 0.2;
    master = ctx.createGain();
    master.gain.value = MASTER;
    master.connect(comp);
    comp.connect(ctx.destination);

    const len = Math.floor(ctx.sampleRate * 1);
    noiseBuf = ctx.createBuffer(1, len, ctx.sampleRate);
    const d = noiseBuf.getChannelData(0);
    for (let i = 0; i < len; i++) d[i] = Math.random() * 2 - 1;
  }

  const ready = () => !!ctx && ctx.state !== 'closed';

  function env(g, t0, peak, a, d) {
    g.gain.setValueAtTime(0.0001, t0);
    g.gain.linearRampToValueAtTime(peak, t0 + a);
    g.gain.exponentialRampToValueAtTime(0.0001, t0 + a + d);
  }

  function noiseHit(o) {
    if (!ready()) return;
    const t0 = ctx.currentTime + (o.delay || 0);
    const src = ctx.createBufferSource();
    src.buffer = noiseBuf;
    const flt = ctx.createBiquadFilter();
    flt.type = o.type || 'lowpass';
    flt.Q.value = o.q == null ? 0.8 : o.q;
    flt.frequency.setValueAtTime(o.f0 || 3000, t0);
    flt.frequency.exponentialRampToValueAtTime(Math.max(40, o.f1 || 400), t0 + (o.dur || 0.1));
    const g = ctx.createGain();
    env(g, t0, o.peak == null ? 0.8 : o.peak, o.a || 0.002, o.dur || 0.1);
    src.connect(flt);
    flt.connect(g);
    g.connect(master);
    src.start(t0);
    src.stop(t0 + (o.dur || 0.1) + (o.a || 0.002) + 0.08);
  }

  function tone(o) {
    if (!ready()) return;
    const t0 = ctx.currentTime + (o.delay || 0);
    const osc = ctx.createOscillator();
    osc.type = o.type || 'sine';
    osc.frequency.setValueAtTime(o.f0 || 440, t0);
    if (o.f1) osc.frequency.exponentialRampToValueAtTime(Math.max(20, o.f1), t0 + (o.dur || 0.15));
    const g = ctx.createGain();
    env(g, t0, o.peak == null ? 0.3 : o.peak, o.a || 0.004, o.dur || 0.15);
    osc.connect(g);
    g.connect(master);
    osc.start(t0);
    osc.stop(t0 + (o.dur || 0.15) + (o.a || 0.004) + 0.08);
  }

  return {
    init,
    ready,
    /* 开火：低频气流 + 高频爆裂 + 一记闷响 */
    shot() {
      noiseHit({ dur: 0.11, type: 'lowpass', f0: 3600, f1: 360, q: 0.7, peak: 0.9, a: 0.001 });
      noiseHit({ dur: 0.035, type: 'highpass', f0: 2200, f1: 1100, q: 0.5, peak: 0.38, a: 0.001 });
      tone({ type: 'sine', f0: 155, f1: 50, dur: 0.09, peak: 0.7, a: 0.002 });
    },
    /* 命中：连击越高音越亮 */
    hit(combo) {
      const f = 620 + Math.min(combo, 12) * 58;
      tone({ type: 'triangle', f0: f, f1: f * 1.01, dur: 0.13, peak: 0.34, a: 0.002 });
      tone({ type: 'sine', f0: f * 1.5, dur: 0.1, peak: 0.18, a: 0.002, delay: 0.014 });
      noiseHit({ dur: 0.045, type: 'bandpass', f0: 3400, f1: 2400, q: 1.5, peak: 0.2, a: 0.001 });
    },
    /* 打错词 */
    wrong() {
      tone({ type: 'square', f0: 150, f1: 86, dur: 0.2, peak: 0.26, a: 0.004 });
      tone({ type: 'sawtooth', f0: 118, f1: 70, dur: 0.22, peak: 0.15, a: 0.004, delay: 0.01 });
    },
    /* 空仓 */
    dry() {
      noiseHit({ dur: 0.025, type: 'highpass', f0: 2600, f1: 1800, q: 0.6, peak: 0.22, a: 0.001 });
      tone({ type: 'square', f0: 320, f1: 240, dur: 0.03, peak: 0.08, a: 0.001 });
    },
    /* 弹匣脱出 */
    reloadOut() {
      noiseHit({ dur: 0.06, type: 'bandpass', f0: 800, f1: 1500, q: 1.6, peak: 0.32, a: 0.002 });
      tone({ type: 'square', f0: 250, f1: 150, dur: 0.05, peak: 0.13, a: 0.002, delay: 0.015 });
    },
    /* 弹匣推入 */
    reloadIn() {
      noiseHit({ dur: 0.07, type: 'bandpass', f0: 1500, f1: 900, q: 1.3, peak: 0.36, a: 0.002 });
      tone({ type: 'square', f0: 190, f1: 120, dur: 0.05, peak: 0.16, a: 0.002, delay: 0.02 });
    },
    /* 开局三连音 */
    start() {
      tone({ type: 'triangle', f0: 392, dur: 0.12, peak: 0.2 });
      tone({ type: 'triangle', f0: 523, dur: 0.12, peak: 0.2, delay: 0.09 });
      tone({ type: 'triangle', f0: 659, dur: 0.2, peak: 0.24, delay: 0.18 });
    },
    /* 结算下行音 */
    end() {
      tone({ type: 'triangle', f0: 523, dur: 0.14, peak: 0.2 });
      tone({ type: 'triangle', f0: 392, dur: 0.16, peak: 0.2, delay: 0.12 });
      tone({ type: 'triangle', f0: 294, dur: 0.32, peak: 0.22, delay: 0.25 });
    },
    /* UI 点击 */
    ui() {
      tone({ type: 'sine', f0: 760, dur: 0.05, peak: 0.14, a: 0.003 });
    }
  };
})();
